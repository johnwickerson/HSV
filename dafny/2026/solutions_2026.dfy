// Dafny assessment 2026
// ------ SOLUTIONS ------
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
  sorted_between(A, 0, A.Length)
}

function min (m:int, n:int) : int
  ensures min(m, n) == m || min(m, n) == n
  ensures min(m, n) <= m
  ensures min(m, n) <= n
{
  if m < n then m else n
}

function min_between (A:array<int>, lo:int, hi:int) : int
  requires 0 <= lo < hi <= A.Length
  ensures exists i :: lo <= i < hi && min_between(A, lo, hi) == A[i]
  ensures forall i :: lo <= i < hi ==> min_between(A, lo, hi) <= A[i]
  reads A
  decreases A.Length - lo
{
  if lo == hi - 1 then
    A[lo]
  else
    min (A[lo], min_between (A, lo + 1, hi))
}

method rotate_right(A:array<int>)
  requires 0 < A.Length
  requires sorted_between(A, 0, A.Length - 1)
  requires 1 < A.Length ==> A[A.Length - 1] <= min_between(A, 0, A.Length - 1)
  ensures sorted(A)
  modifies A
{
  var j := A.Length - 1;
  while 0 < j
    invariant 0 <= j
    invariant sorted_between(A, 0, j)
    invariant A[j] <= min_between(A, 0, A.Length)
    invariant 0 < j < A.Length - 1 ==> A[j - 1] <= min_between(A, j + 1, A.Length)
    invariant sorted_between(A, j, A.Length)
  {
    A[j], A[j - 1] := A[j - 1], A[j];
    j := j - 1;
  }
}

method rotate_right2(A:array<int>)
  requires 0 < A.Length
  requires sorted_between(A, 0, A.Length - 1)
  requires 1 < A.Length ==> A[A.Length - 1] <= min_between(A, 0, A.Length - 1)
  ensures sorted(A)
  modifies A
{
  var j := A.Length - 1;
  var tmp := A[j];
  while 0 < j
    invariant 0 <= j
    invariant sorted_between(A, 0, j)
    invariant sorted_between(A, j, A.Length)
    invariant tmp <= min_between(A, 0, A.Length)
    invariant forall k, l :: 0 <= k <= j < l < A.Length ==> A[k] <= A[l]
  {
    A[j] := A[j - 1];
    j := j - 1;
  }
  A[0] := tmp;
}

method rotate_right_between(A:array<int>, lo:int, hi:int)
  requires 0 <= lo < hi < A.Length
  requires sorted_between(A, lo, hi)
  requires A[hi] <= min_between(A, lo, hi)
  ensures sorted_between(A, lo, hi + 1)
  ensures old (min_between(A, lo, hi + 1)) == min_between(A, lo, hi + 1)
  ensures forall i :: 0 <= i < lo || hi < i < A.Length ==> old(A[i]) == A[i]
  modifies A
{
  var j := hi;
  while lo < j
    invariant lo <= j
    invariant sorted_between(A, lo, j)
    invariant A[j] <= min_between(A, lo, hi + 1)
    invariant lo < j < hi ==> A[j - 1] <= min_between(A, j + 1, hi + 1)
    invariant sorted_between(A, j, hi + 1)
    invariant old(min_between(A, lo, hi + 1)) == min_between(A, lo, hi + 1)
    invariant forall i :: 0 <= i < lo || hi < i < A.Length ==> old(A[i]) == A[i]
  {
    A[j], A[j - 1] := A[j - 1], A[j];
    j := j - 1;
  }
}

method merge(A:array<int>, lo1:int, lo2:int, hi:int)
  requires 0 <= lo1 <= lo2 <= hi <= A.Length
  requires sorted_between(A, lo1, lo2)
  requires sorted_between(A, lo2, hi)
  ensures sorted_between(A, lo1, hi)
  ensures forall i :: 0 <= i < lo1 || hi <= i < A.Length ==> old(A[i]) == A[i]
  ensures lo1 < hi ==> old(min_between(A, lo1, hi)) == min_between(A, lo1, hi)
  decreases hi - lo1
  modifies A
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
  requires 0 <= lo <= hi <= A.Length
  decreases hi - lo
  ensures sorted_between(A, lo, hi)
  ensures forall i :: 0 <= i < lo || hi <= i < A.Length ==> old(A[i]) == A[i]
  modifies A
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