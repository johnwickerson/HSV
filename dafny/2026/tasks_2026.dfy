// Dafny assessment 2026
//
// Authors: John Wickerson

predicate sorted_between(A:array<int>, lo:int, hi:int)
  reads A
  requires 0 <= lo <= hi <= A.Length
{
  forall m,n :: lo <= m < n < hi ==> A[m] <= A[n]
}

predicate sorted(A:array<int>)
  reads A
{
  forall m,n :: 0 <= m < n < A.Length ==> A[m] <= A[n]
}

// Task 1: Brief answers

// 1. ...
// 2. ... 
// 3. ...

// Now specify and verify 'rotate_right'.

method rotate_right(A:array<int>)
  modifies A
{
  var j := A.Length - 1;
  while 0 < j
  {
    A[j], A[j - 1] := A[j - 1], A[j];
    j := j - 1;
  }
}

// Task 2: Implement 'rotate_right2' according to the description
// given in the attached PDF. Verify it against the same spec 
// as rotate_right.

method rotate_right2(A:array<int>)
  modifies A
{
  // Todo
}

// Task 3: Verify the 'mergesort' method. Along the way, you will 
// need to write a spec for its three helper methods, 'rotate_right_between', 
// 'merge' and 'mergesort_between', and verify those too.

method rotate_right_between(A:array<int>, lo:int, hi:int)
{
  var j := hi;
  while lo < j
  {
    A[j], A[j - 1] := A[j - 1], A[j];
    j := j - 1;
  }
}

method merge(A:array<int>, lo1:int, lo2:int, hi:int)
{
  if lo1 < lo2 && lo2 < hi {
    if A[lo1] <= A[lo2] {
      merge (A, lo1 + 1, lo2, hi);
    } else {
      rotate_right_between(A, lo1, lo2);
      merge (A, lo1 + 1, lo2 + 1, hi);
    }
  }
}

method mergesort_between(A:array<int>, lo:int, hi:int)
{
  if lo + 1 < hi {
    var m := (lo + hi) / 2;
    mergesort_between(A, lo, m);
    mergesort_between(A, m, hi);
    merge(A, lo, m, hi);
  }
}

method mergesort(A:array<int>)
  ensures sorted(A)
  modifies A
{
  mergesort_between(A, 0, A.Length);
}

method Main() {
  var A:array<int> := new int[7] [4,0,1,9,7,1,2];
  print "Before: ", A[0], A[1], A[2], A[3], 
        A[4], A[5], A[6], "\n";
  mergesort(A);
  print "After:  ", A[0], A[1], A[2], A[3], 
        A[4], A[5], A[6], "\n";
}