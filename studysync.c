/*
 * STUDYSYNC (compact) - Smart Academic Priority & Study Planner
 * Unit 1: Merge sort (subjects by marks), Insertion sort (deadlines), Linear search (tasks)
 * Unit 2: Singly linked list (tasks)
 * Unit 3: Stack (undo), Circular queue (study queue)
 * Unit 4: AVL tree (subjects), Min-heap (priority planner)
 * Unit 5: Graph (prerequisites), DFS cycle check, BFS, Topological sort
 * Compile: gcc studysync_lite.c -o studysync_lite        Run: .\studysync_lite
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <time.h>

#define MAXS 30
#define MAXQ 50
#define MAXU 50
#define DATA_FILE "studysync_data.txt"

typedef struct { char name[40]; float marks; int active; } Subject;
typedef struct Task { int id, sub, pri, done; char title[60], due[11]; struct Task *next; } Task;
typedef struct Node { int idx, height; struct Node *left, *right; } Node;   /* AVL node -> subs[idx] */
typedef struct { int type; Task snap; } Action;                             /* 0 add, 1 complete, 2 delete */

Subject subs[MAXS]; int nsubs = 0;      /* subject slots (graph uses the same indexes) */
Task *head = NULL; int nextId = 1;      /* linked list of tasks */
Action st[MAXU]; int top = -1;          /* undo stack */
int q[MAXQ], qf = 0, qn = 0;            /* circular queue of task ids */
int g[MAXS][MAXS];                      /* g[a][b] = 1 : a is a prerequisite of b */
Node *root = NULL;                      /* AVL tree of subjects (by name) */
void save(void);

/* ---------- input helpers ---------- */
void readLine(const char *p, char *b, int n) {
    printf("%s", p);
    if (!fgets(b, n, stdin)) { puts("\nInput closed."); save(); exit(0); }
    b[strcspn(b, "\r\n")] = 0;
    for (char *c = b; *c; c++) if (*c == '|') *c = '/';      /* '|' separates fields in the file */
}
int readInt(const char *p, int lo, int hi) {
    char b[40], *e; long v;
    for (;;) {
        readLine(p, b, 40); v = strtol(b, &e, 10);
        if (b[0] && !*e && v >= lo && v <= hi) return (int)v;
        printf("Enter a whole number between %d and %d.\n", lo, hi);
    }
}
float readMarks(void) {
    char b[40], *e; float v;
    for (;;) {
        readLine("Marks (0-100): ", b, 40); v = (float)strtod(b, &e);
        if (b[0] && !*e && v >= 0 && v <= 100) return v;
        puts("Marks must be between 0 and 100.");
    }
}
void readDate(char *out) {
    char b[40];
    for (;;) {
        readLine("Deadline (YYYY-MM-DD): ", b, 40);
        int ok = strlen(b) == 10 && b[4] == '-' && b[7] == '-';
        for (int i = 0; ok && i < 10; i++) if (i != 4 && i != 7 && !isdigit((unsigned char)b[i])) ok = 0;
        int m = ok ? atoi(b + 5) : 0, d = ok ? atoi(b + 8) : 0;
        if (ok && m >= 1 && m <= 12 && d >= 1 && d <= 31) { strcpy(out, b); return; }
        puts("Invalid date. Example: 2026-11-05");
    }
}
int ci(const char *a, const char *b) {                       /* case-insensitive compare */
    while (*a && *b && tolower((unsigned char)*a) == tolower((unsigned char)*b)) a++, b++;
    return tolower((unsigned char)*a) - tolower((unsigned char)*b);
}
int has(const char *h, const char *n) {                      /* case-insensitive substring */
    for (; *h; h++) {
        const char *x = h, *y = n;
        while (*x && *y && tolower((unsigned char)*x) == tolower((unsigned char)*y)) x++, y++;
        if (!*y) return 1;
    }
    return !*n;
}

/* ---------- AVL tree of subjects (Unit 4) ---------- */
int H(Node *n) { return n ? n->height : 0; }
void upd(Node *n) { int a = H(n->left), b = H(n->right); n->height = 1 + (a > b ? a : b); }
Node *rotR(Node *y) { Node *x = y->left; y->left = x->right; x->right = y; upd(y); upd(x); return x; }
Node *rotL(Node *x) { Node *y = x->right; x->right = y->left; y->left = x; upd(x); upd(y); return y; }
Node *insertAVL(Node *n, int idx) {
    if (!n) { Node *x = calloc(1, sizeof(Node)); x->idx = idx; x->height = 1; return x; }
    if (ci(subs[idx].name, subs[n->idx].name) < 0) n->left = insertAVL(n->left, idx);
    else n->right = insertAVL(n->right, idx);
    upd(n);
    int bf = H(n->left) - H(n->right);
    if (bf > 1) { if (H(n->left->left) < H(n->left->right)) n->left = rotL(n->left); return rotR(n); }
    if (bf < -1) { if (H(n->right->right) < H(n->right->left)) n->right = rotR(n->right); return rotL(n); }
    return n;
}
void freeTree(Node *n) { if (n) { freeTree(n->left); freeTree(n->right); free(n); } }
void rebuild(void) {                                         /* rebuild tree from active subjects */
    freeTree(root); root = NULL;
    for (int i = 0; i < nsubs; i++) if (subs[i].active) root = insertAVL(root, i);
}
int avlFind(const char *name, int *steps) {                  /* returns subject index or -1 */
    Node *n = root; *steps = 0;
    while (n) {
        int c = ci(name, subs[n->idx].name); (*steps)++;
        if (c == 0) return n->idx;
        n = c < 0 ? n->left : n->right;
    }
    return -1;
}
void inorder(Node *n) { if (!n) return; inorder(n->left); printf("  %-20s %.1f\n", subs[n->idx].name, subs[n->idx].marks); inorder(n->right); }
void preorder(Node *n) { if (!n) return; printf("  %s\n", subs[n->idx].name); preorder(n->left); preorder(n->right); }
void sideways(Node *n, int d) {
    if (!n) return;
    sideways(n->right, d + 1);
    printf("%*s%s\n", d * 6, "", subs[n->idx].name);
    sideways(n->left, d + 1);
}

/* ---------- tasks: singly linked list (Unit 2) ---------- */
Task *findTask(int id) { for (Task *t = head; t; t = t->next) if (t->id == id) return t; return NULL; }
void appendTask(Task *n) {
    n->next = NULL;
    if (!head) { head = n; return; }
    Task *t = head; while (t->next) t = t->next; t->next = n;
}
int removeTask(int id) {
    Task *p = NULL, *t = head;
    while (t && t->id != id) { p = t; t = t->next; }
    if (!t) return 0;
    if (p) p->next = t->next; else head = t->next;
    free(t); return 1;
}
long daysFromCivil(int y, int m, int d) {                   /* days since 1970-01-01 */
    y -= m <= 2;
    long era = (y >= 0 ? y : y - 399) / 400;
    int yoe = (int)(y - era * 400);
    int doy = (153 * (m + (m > 2 ? -3 : 9)) + 2) / 5 + d - 1;
    int doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    return era * 146097 + doe - 719468;
}
long daysLeft(const char *date) {                            /* deadline minus today, in days */
    time_t now = time(NULL); struct tm *lt = localtime(&now);
    return daysFromCivil(atoi(date), atoi(date + 5), atoi(date + 8))
         - daysFromCivil(lt->tm_year + 1900, lt->tm_mon + 1, lt->tm_mday);
}
void printTask(Task *t) {
    char info[40] = "";
    long dl = daysLeft(t->due);
    if (!t->done) {
        if (dl > 0) sprintf(info, "%ld day(s) left", dl);
        else if (dl == 0) strcpy(info, "DUE TODAY");
        else sprintf(info, "OVERDUE by %ld day(s)", -dl);
    }
    printf("  #%-3d [%c] %-28s %-14s %s  P%d  %s\n", t->id, t->done ? 'x' : ' ', t->title,
           subs[t->sub].name, t->due, t->pri, info);
}
Task **pending(int *n) {                                     /* array of pending tasks */
    int c = 0; for (Task *t = head; t; t = t->next) if (!t->done) c++;
    Task **a = malloc(sizeof(Task *) * (c + 1)); *n = 0;
    for (Task *t = head; t; t = t->next) if (!t->done) a[(*n)++] = t;
    return a;
}

/* ---------- undo: stack (Unit 3) ---------- */
void push(int type, Task *t) {
    if (top == MAXU - 1) { memmove(st, st + 1, sizeof(Action) * (MAXU - 1)); top--; }
    st[++top].type = type; st[top].snap = *t; st[top].snap.next = NULL;
}
void undo(void) {
    if (top < 0) { puts("Nothing to undo."); return; }
    Action a = st[top--]; Task *t = findTask(a.snap.id);
    if (a.type == 0) { removeTask(a.snap.id); puts("Undone: the added task was removed."); }
    else if (a.type == 1) { if (t) t->done = 0; puts("Undone: the task is pending again."); }
    else { Task *n = malloc(sizeof(Task)); *n = a.snap; appendTask(n); puts("Undone: the deleted task is restored."); }
}

/* ---------- sorting (Unit 1) ---------- */
void mergeSort(Subject **a, Subject **t, int l, int r) {     /* highest marks first */
    if (l >= r) return;
    int m = (l + r) / 2, i = l, j = m + 1, k = l;
    mergeSort(a, t, l, m); mergeSort(a, t, m + 1, r);
    while (i <= m && j <= r) t[k++] = a[i]->marks >= a[j]->marks ? a[i++] : a[j++];
    while (i <= m) t[k++] = a[i++];
    while (j <= r) t[k++] = a[j++];
    for (k = l; k <= r; k++) a[k] = t[k];
}
void insertionSortByDue(Task **a, int n) {
    for (int i = 1; i < n; i++) {
        Task *key = a[i]; int j = i - 1;
        while (j >= 0 && strcmp(a[j]->due, key->due) > 0) { a[j + 1] = a[j]; j--; }
        a[j + 1] = key;
    }
}

/* ---------- priority planner: min-heap (Unit 4) ---------- */
int before(Task *a, Task *b) { return a->pri < b->pri || (a->pri == b->pri && strcmp(a->due, b->due) < 0); }
void sift(Task **h, int n, int i) {
    for (;;) {
        int l = 2 * i + 1, r = l + 1, m = i;
        if (l < n && before(h[l], h[m])) m = l;
        if (r < n && before(h[r], h[m])) m = r;
        if (m == i) return;
        Task *t = h[i]; h[i] = h[m]; h[m] = t; i = m;
    }
}
Task **byPriority(int *n) {                                  /* heapify, then pop one by one */
    Task **h = pending(n), **out = malloc(sizeof(Task *) * (*n + 1)); int m = *n;
    for (int i = m / 2 - 1; i >= 0; i--) sift(h, m, i);
    for (int k = 0; k < *n; k++) { out[k] = h[0]; h[0] = h[--m]; sift(h, m, 0); }
    free(h); return out;
}

/* ---------- study queue: circular queue (Unit 3) ---------- */
int inQueue(int id) { for (int i = 0; i < qn; i++) if (q[(qf + i) % MAXQ] == id) return 1; return 0; }
int enqueue(int id) { if (qn == MAXQ) return 0; q[(qf + qn) % MAXQ] = id; qn++; return 1; }

/* ---------- prerequisite graph (Unit 5) ---------- */
int reach(int a, int b, int *seen) {                         /* DFS: can we get from a to b? */
    if (a == b) return 1;
    seen[a] = 1;
    for (int i = 0; i < nsubs; i++) if (g[a][i] && !seen[i] && reach(i, b, seen)) return 1;
    return 0;
}
void studyOrder(void) {                                      /* Kahn's topological sort */
    int indeg[MAXS] = {0}, qu[MAXS], f = 0, r = 0, done = 0, total = 0;
    for (int i = 0; i < nsubs; i++) for (int j = 0; j < nsubs; j++) if (g[i][j]) indeg[j]++;
    for (int i = 0; i < nsubs; i++) if (subs[i].active) { total++; if (!indeg[i]) qu[r++] = i; }
    puts("Suggested study order:");
    while (f < r) {
        int u = qu[f++]; printf("  %d. %s\n", ++done, subs[u].name);
        for (int v = 0; v < nsubs; v++) if (g[u][v] && --indeg[v] == 0) qu[r++] = v;
    }
    if (done < total) puts("A cycle exists, so a valid order is not possible.");
}
void bfs(int s) {
    int seen[MAXS] = {0}, qu[MAXS], f = 0, r = 0;
    qu[r++] = s; seen[s] = 1;
    while (f < r) {
        int u = qu[f++]; printf("%s ", subs[u].name);
        for (int v = 0; v < nsubs; v++) if (g[u][v] && !seen[v]) { seen[v] = 1; qu[r++] = v; }
    }
    puts("");
}
int askSubject(const char *prompt) {
    char n[40]; int st2; readLine(prompt, n, 40);
    int i = avlFind(n, &st2);
    if (i < 0) puts("Subject not found.");
    return i;
}
void graphMenu(void) {
    puts("\n1 Add prerequisite   2 View graph   3 BFS from a subject   4 Study order   0 Back");
    int c = readInt("Choose: ", 0, 4);
    if (c == 1) {
        int a = askSubject("Prerequisite subject: "); if (a < 0) return;
        int b = askSubject("Subject that needs it: "); if (b < 0) return;
        int seen[MAXS] = {0};
        if (a == b) puts("A subject cannot be its own prerequisite.");
        else if (g[a][b]) puts("That link already exists.");
        else if (reach(b, a, seen)) puts("Rejected: this would create a cycle.");
        else { g[a][b] = 1; printf("Added: %s -> %s\n", subs[a].name, subs[b].name); }
    } else if (c == 2) {
        for (int i = 0; i < nsubs; i++) if (subs[i].active) {
            printf("  %s ->", subs[i].name);
            for (int j = 0; j < nsubs; j++) if (g[i][j]) printf(" %s", subs[j].name);
            puts("");
        }
    } else if (c == 3) { int s = askSubject("Start subject: "); if (s >= 0) bfs(s); }
    else if (c == 4) studyOrder();
}

/* ---------- menu actions ---------- */
void addSubject(void) {
    char n[40]; int steps;
    if (nsubs == MAXS) { puts("Subject limit reached."); return; }
    readLine("Subject name: ", n, 40);
    if (!n[0]) { puts("Name cannot be empty."); return; }
    if (avlFind(n, &steps) >= 0) { puts("Subject already exists."); return; }
    strcpy(subs[nsubs].name, n); subs[nsubs].marks = readMarks(); subs[nsubs].active = 1;
    root = insertAVL(root, nsubs++);
    puts("Subject added.");
}
void addTask(void) {
    if (!root) { puts("Add a subject first."); return; }
    int s = askSubject("Subject name: "); if (s < 0) return;
    Task *t = calloc(1, sizeof(Task));
    readLine("Task title: ", t->title, 60);
    if (!t->title[0]) { puts("Title cannot be empty."); free(t); return; }
    readDate(t->due); t->pri = readInt("Priority (1=highest, 5=lowest): ", 1, 5);
    t->sub = s; t->id = nextId++;
    appendTask(t); push(0, t);
    printf("Task added. ID: %d\n", t->id);
}
void viewTasks(void) {
    if (!head) { puts("No tasks yet."); return; }
    for (Task *t = head; t; t = t->next) printTask(t);
}
void completeTask(void) {
    viewTasks(); if (!head) return;
    Task *t = findTask(readInt("Task ID to complete: ", 1, 1000000));
    if (!t) puts("Task not found.");
    else if (t->done) puts("Already completed.");
    else { t->done = 1; push(1, t); puts("Task marked as completed."); }
}
void search(void) {
    int c = readInt("1 Search subject (AVL tree)   2 Search task by keyword: ", 1, 2), steps, found = 0;
    char k[60];
    if (c == 1) {
        readLine("Subject name: ", k, 60);
        int i = avlFind(k, &steps);
        if (i >= 0) printf("Found %s, marks %.1f (%d comparison(s)).\n", subs[i].name, subs[i].marks, steps);
        else printf("Not found (%d comparison(s)).\n", steps);
    } else {
        readLine("Keyword: ", k, 60);
        for (Task *t = head; t; t = t->next) if (has(t->title, k)) { printTask(t); found = 1; }
        if (!found) puts("No matching task.");
    }
}
void sortSubjects(void) {
    Subject *a[MAXS], *t[MAXS]; int n = 0;
    for (int i = 0; i < nsubs; i++) if (subs[i].active) a[n++] = &subs[i];
    if (!n) { puts("No subjects."); return; }
    mergeSort(a, t, 0, n - 1);
    puts("Subjects by marks (merge sort):");
    for (int i = 0; i < n; i++) printf("  %d. %-20s %.1f\n", i + 1, a[i]->name, a[i]->marks);
}
void deadlines(void) {
    int n; Task **a = pending(&n);
    if (!n) puts("No pending tasks.");
    else { insertionSortByDue(a, n); puts("Pending tasks by deadline (insertion sort):"); for (int i = 0; i < n; i++) printTask(a[i]); }
    free(a);
}
void planner(void) {
    int n; Task **a = byPriority(&n);
    if (!n) puts("No pending tasks.");
    else { puts("Study plan: highest priority first, then earliest deadline (heap):"); for (int i = 0; i < n; i++) printTask(a[i]); }
    free(a);
}
void deleteItem(void) {
    int c = readInt("1 Delete task   2 Delete subject: ", 1, 2);
    if (c == 1) {
        viewTasks(); if (!head) return;
        Task *t = findTask(readInt("Task ID: ", 1, 1000000));
        if (!t) { puts("Task not found."); return; }
        push(2, t); removeTask(t->id); puts("Task deleted (you can undo this).");
    } else {
        int s = askSubject("Subject name: "); if (s < 0) return;
        for (Task *t = head, *nx; t; t = nx) { nx = t->next; if (t->sub == s) removeTask(t->id); }
        for (int i = 0; i < nsubs; i++) g[s][i] = g[i][s] = 0;
        subs[s].active = 0; rebuild(); top = -1;
        puts("Subject and its tasks deleted.");
    }
}
void queueMenu(void) {
    puts("\n1 Enqueue a task   2 Serve next   3 View queue   4 Queue top 5 priority tasks   0 Back");
    int c = readInt("Choose: ", 0, 4), n;
    if (c == 1) {
        viewTasks(); if (!head) return;
        int id = readInt("Task ID: ", 1, 1000000); Task *t = findTask(id);
        if (!t || t->done) puts("Task not found or already completed.");
        else if (inQueue(id)) puts("Already in the queue.");
        else if (!enqueue(id)) puts("Queue is full.");
        else puts("Task added to the study queue.");
    } else if (c == 2) {
        Task *t = NULL;
        while (qn && !t) { t = findTask(q[qf]); qf = (qf + 1) % MAXQ; qn--; if (t && t->done) t = NULL; }
        if (!t) { puts("Study queue is empty."); return; }
        printf("Study this now:\n"); printTask(t);
        char a[10]; readLine("Mark as completed (y/n)? ", a, 10);
        if (tolower((unsigned char)a[0]) == 'y') { t->done = 1; push(1, t); puts("Marked completed."); }
    } else if (c == 3) {
        if (!qn) puts("Study queue is empty.");
        for (int i = 0; i < qn; i++) { Task *t = findTask(q[(qf + i) % MAXQ]); if (t) printTask(t); }
    } else if (c == 4) {
        Task **a = byPriority(&n); int added = 0;
        for (int i = 0; i < n && added < 5; i++) if (!inQueue(a[i]->id) && enqueue(a[i]->id)) added++;
        free(a); printf("Added %d task(s) to the queue.\n", added);
    }
}
void treeMenu(void) {
    if (!root) { puts("Add subjects first."); return; }
    puts("\n1 In-order (A-Z)   2 Pre-order   3 Draw tree sideways   4 Tree height   0 Back");
    int c = readInt("Choose: ", 0, 4);
    if (c == 1) inorder(root); else if (c == 2) preorder(root);
    else if (c == 3) sideways(root, 0);
    else if (c == 4) printf("AVL tree height: %d (stays balanced using rotations)\n", H(root));
}

/* ---------- file storage ---------- */
void save(void) {
    FILE *f = fopen(DATA_FILE, "w"); if (!f) return;
    fprintf(f, "%d\n", nextId);
    for (int i = 0; i < nsubs; i++) fprintf(f, "S|%d|%s|%.1f|%d\n", i, subs[i].name, subs[i].marks, subs[i].active);
    for (Task *t = head; t; t = t->next) fprintf(f, "T|%d|%d|%d|%d|%s|%s\n", t->id, t->sub, t->pri, t->done, t->due, t->title);
    for (int i = 0; i < nsubs; i++) for (int j = 0; j < nsubs; j++) if (g[i][j]) fprintf(f, "E|%d|%d\n", i, j);
    fclose(f);
}
void load(void) {
    FILE *f = fopen(DATA_FILE, "r"); char line[300]; if (!f) return;
    if (fgets(line, 300, f)) nextId = atoi(line);
    while (fgets(line, 300, f)) {
        line[strcspn(line, "\r\n")] = 0;
        if (line[0] == 'S') {
            int i, act; float m; char n[40];
            if (sscanf(line + 2, "%d|%39[^|]|%f|%d", &i, n, &m, &act) == 4 && i >= 0 && i < MAXS) {
                strcpy(subs[i].name, n); subs[i].marks = m; subs[i].active = act; if (i >= nsubs) nsubs = i + 1;
            }
        } else if (line[0] == 'T') {
            Task *t = calloc(1, sizeof(Task));
            if (sscanf(line + 2, "%d|%d|%d|%d|%10[^|]|%59[^\n]", &t->id, &t->sub, &t->pri, &t->done, t->due, t->title) == 6
                && t->sub >= 0 && t->sub < MAXS) appendTask(t);
            else free(t);
        } else if (line[0] == 'E') {
            int a, b; if (sscanf(line + 2, "%d|%d", &a, &b) == 2 && a >= 0 && b >= 0 && a < MAXS && b < MAXS) g[a][b] = 1;
        }
    }
    fclose(f); rebuild();
}

/* ---------- main ---------- */
int main(void) {
    load();
    for (;;) {
        printf("\n============================================================\n"
               "                       STUDYSYNC\n"
               "          Smart Academic Priority & Study Planner\n"
               "============================================================\n"
               " 1. Add Subject                  2. View All Subjects\n"
               " 3. Add Study Task               4. View All Study Tasks\n"
               " 5. Mark Task as Completed       6. Undo Last Action\n"
               " 7. Search Subject or Task       8. Sort Subjects by Marks\n"
               " 9. View Upcoming Deadlines     10. Arrange Tasks by Priority\n"
               "11. Delete Subject or Task      12. Manage Study Task Queue\n"
               "13. View Academic Records Tree  14. Subject Prerequisite Graph\n"
               "15. Exit\n"
               "============================================================\n");
        switch (readInt("Enter your choice: ", 1, 15)) {
            case 1: addSubject(); break;
            case 2: if (root) inorder(root); else puts("No subjects yet."); break;
            case 3: addTask(); break;
            case 4: viewTasks(); break;
            case 5: completeTask(); break;
            case 6: undo(); break;
            case 7: search(); break;
            case 8: sortSubjects(); break;
            case 9: deadlines(); break;
            case 10: planner(); break;
            case 11: deleteItem(); break;
            case 12: queueMenu(); break;
            case 13: treeMenu(); break;
            case 14: graphMenu(); break;
            case 15: save(); puts("Data saved. Goodbye!"); return 0;
        }
        save();
    }
}
