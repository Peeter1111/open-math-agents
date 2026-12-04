import OMAStatements.S_oeis_a245595


open Finset
namespace BellStirling

lemma stirling_binom (n k : ℕ) :
    Nat.stirlingSecond (n+1) (k+1) =
      ∑ i ∈ Finset.range (n+1), n.choose i * Nat.stirlingSecond i k := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [Nat.stirlingSecond]
  | succ n ih =>
    have hs := Finset.sum_choose_succ_mul (R := ℕ) (fun i _ => Nat.stirlingSecond i k) n
    simp only [Nat.cast_id] at hs
    rw [hs]
    cases k with
    | zero =>
      rw [← ih 0]
      simp [Nat.stirlingSecond_one_right]
    | succ k =>
      have hsum : (∑ i ∈ Finset.range (n+1), n.choose i * Nat.stirlingSecond (i+1) (k+1)) =
          (k+1)*(∑ i ∈ Finset.range (n+1), n.choose i * Nat.stirlingSecond i (k+1)) +
          ∑ i ∈ Finset.range (n+1), n.choose i * Nat.stirlingSecond i k := by
        calc
          _ = ∑ i ∈ Finset.range (n+1), ((k+1)*(n.choose i * Nat.stirlingSecond i (k+1)) +
              n.choose i * Nat.stirlingSecond i k) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Nat.stirlingSecond_succ_succ]
            ring
          _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum]
      rw [← ih (k+1), ← ih k]
      rw [Nat.stirlingSecond_succ_succ]
      ring

def sumStirling (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n+1), Nat.stirlingSecond n k

theorem sumStirling_succ (n : ℕ) :
    sumStirling (n+1) = ∑ i ∈ Finset.range (n+1), n.choose i * sumStirling i := by
  unfold sumStirling
  rw [Finset.sum_range_succ']
  simp only [Nat.stirlingSecond_succ_zero, add_zero]
  simp_rw [stirling_binom]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  have hi' := Finset.mem_range.mp hi
  symm
  have hsub : Finset.range (i+1) ⊆ Finset.range (n+1) := Finset.range_mono (Nat.succ_le_succ (Nat.le_of_lt_succ hi'))
  apply Finset.sum_subset hsub
  intro k hk hk'
  rw [Nat.stirlingSecond_eq_zero_of_lt (by simp at hk'; omega), mul_zero]

lemma bell_succ' (n : ℕ) :
    Nat.bell (n+1) = ∑ i ∈ Finset.range (n+1), n.choose i * Nat.bell i := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
  calc
    _ = ∑ i ∈ Finset.range (n+1), n.choose (n-i) * Nat.bell (n-i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hi)]
    _ = _ := by
      simpa using Finset.sum_range_reflect (fun i => n.choose i * Nat.bell i) (n+1)

theorem bell_eq_sumStirling (n : ℕ) : Nat.bell n = sumStirling n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [sumStirling]
    | succ n =>
      rw [bell_succ', sumStirling_succ]
      apply Finset.sum_congr rfl
      intro i hi
      rw [ih i (Finset.mem_range.mp hi)]

def fd (k : ℕ) (f : ℕ → ℤ) (x : ℕ) : ℤ :=
  match k with
  | 0 => f x
  | k+1 => fd k f (x+1) - fd k f x

lemma fd_const (k : ℕ) (c : ℤ) (x : ℕ) : fd (k+1) (fun _ => c) x = 0 := by
  induction k generalizing x with
  | zero => simp [fd]
  | succ k ih =>
    change fd (k+1) (fun _ => c) (x+1) - fd (k+1) (fun _ => c) x = 0
    rw [ih, ih, sub_self]

lemma fd_mulX (k : ℕ) (f : ℕ → ℤ) (x : ℕ) :
    fd (k+1) (fun i => (i:ℤ)*f i) x =
      (x:ℤ)*fd (k+1) f x + (k+1:ℤ)*fd k f (x+1) := by
  induction k generalizing x with
  | zero =>
    simp [fd, Nat.cast_add]
    ring
  | succ k ih =>
    calc
      _ = fd (k+1) (fun i => (i:ℤ)*f i) (x+1) -
          fd (k+1) (fun i => (i:ℤ)*f i) x := rfl
      _ = _ := by
        rw [ih, ih]
        simp only [fd, Nat.cast_add, Nat.cast_one]
        ring

lemma fd_shift (k : ℕ) (f : ℕ → ℤ) (x : ℕ) :
    fd k f (x+1) = fd (k+1) f x + fd k f x := by simp [fd]

theorem fd_power (n k : ℕ) :
    fd k (fun x => (x:ℤ)^n) 0 = (k.factorial:ℤ)*Nat.stirlingSecond n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [fd]
    | succ k => simp [fd_const]
  | succ n ih =>
    cases k with
    | zero => simp [fd]
    | succ k =>
      simp only [pow_succ']
      rw [fd_mulX]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      rw [show (1:ℕ) = 0+1 by rfl, fd_shift k _ 0, ih, ih,
        Nat.factorial_succ, Nat.stirlingSecond_succ_succ]
      push_cast
      ring

theorem fd_eq_sum (k : ℕ) (f : ℕ → ℤ) (x : ℕ) :
    fd k f x = ∑ i ∈ Finset.range (k+1),
      (k.choose i:ℤ) * ((-1:ℤ)^(k-i)*f (x+i)) := by
  induction k generalizing x with
  | zero => simp [fd]
  | succ k ih =>
    rw [Finset.sum_choose_succ_mul (R := ℤ) (fun i j => (-1:ℤ)^j*f (x+i)) k]
    have h₁ : (∑ i ∈ Finset.range (k+1),
        (k.choose i:ℤ)*((-1:ℤ)^(k+1-i)*f (x+i))) = -fd k f x := by
      rw [ih, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      rw [show k+1-i = k-i+1 by simp at hi; omega, pow_succ]
      ring
    have h₂ : (∑ i ∈ Finset.range (k+1),
        (k.choose i:ℤ)*((-1:ℤ)^(k-i)*f (x+(i+1)))) = fd k f (x+1) := by
      rw [ih]
      simp only [Nat.add_comm, Nat.add_left_comm]
    rw [h₁, h₂]
    simp only [fd]
    ring

theorem stirling_factorial_formula (n k : ℕ) :
    (k.factorial:ℤ)*Nat.stirlingSecond n k =
      ∑ i ∈ Finset.range (k+1), (k.choose i:ℤ)*((-1:ℤ)^(k-i)*(i:ℤ)^n) := by
  rw [← fd_power, fd_eq_sum]
  simp

end BellStirling

namespace BellStirling
variable {p : ℕ} [Fact p.Prime]

lemma factorial_ne_zero {k : ℕ} (hk : k < p) :
    (k.factorial : ZMod p) ≠ 0 := by
  intro h
  exact (not_le_of_gt hk) ((Nat.Prime.dvd_factorial (Fact.out : p.Prime)).mp ((ZMod.natCast_eq_zero_iff _ _).mp h))

lemma stirling_mod (n k : ℕ) (hk : k < p) :
    (Nat.stirlingSecond n k : ZMod p) =
      ∑ j ∈ range (k+1), (j : ZMod p)^n * (j.factorial : ZMod p)⁻¹ *
        ((-1 : ZMod p)^(k-j) * ((k-j).factorial : ZMod p)⁻¹) := by
  have h := congrArg (fun z : ℤ => (z : ZMod p)) (stirling_factorial_formula n k)
  push_cast at h
  apply (mul_left_cancel₀ (factorial_ne_zero hk))
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ k := by simpa using hj
  have hc := congrArg (fun z : ℕ => (z : ZMod p)) (Nat.choose_mul_factorial_mul_factorial hj')
  push_cast at hc
  have hj0 := factorial_ne_zero (lt_of_le_of_lt hj' hk)
  have hr0 := factorial_ne_zero (lt_of_le_of_lt (Nat.sub_le k j) hk)
  rw [← hc]
  field_simp [hj0, hr0]

lemma triangular_sum {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → ℕ → R) :
    (∑ k ∈ range (n+1), ∑ j ∈ range (k+1), f j (k-j)) =
      ∑ j ∈ range (n+1), ∑ r ∈ range (n-j+1), f j r := by
  rw [Finset.sum_comm' (t' := range (n+1)) (s' := fun j => Icc j n)
    (by intro k j; simp; omega)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j ≤ n := by simpa using hj
  apply Finset.sum_bij (fun k _ => k-j)
  · intro k hk
    simp at hk ⊢
    omega
  · intro a ha b hb hab
    simp at ha hb
    omega
  · intro r hr
    simp at hr
    refine ⟨j+r, ?_, ?_⟩
    · simp
      omega
    · omega
  · intros
    rfl

theorem bell_mod_formula (n : ℕ) (hn : n < p) :
    (Nat.bell n : ZMod p) =
      ∑ j ∈ range (n+1), (j : ZMod p)^n * (j.factorial : ZMod p)⁻¹ *
        (∑ r ∈ range (n-j+1), (-1 : ZMod p)^r * (r.factorial : ZMod p)⁻¹) := by
  rw [bell_eq_sumStirling, sumStirling, Nat.cast_sum]
  calc
    _ = ∑ k ∈ range (n+1), ∑ j ∈ range (k+1), (j : ZMod p)^n *
          (j.factorial : ZMod p)⁻¹ * ((-1 : ZMod p)^(k-j) * ((k-j).factorial : ZMod p)⁻¹) := by
      apply Finset.sum_congr rfl
      intro k hk
      apply stirling_mod
      simp at hk
      omega
    _ = _ := by
      simp_rw [Finset.mul_sum]
      exact triangular_sum (R := ZMod p) n (fun j r => (j : ZMod p)^n * (j.factorial : ZMod p)⁻¹ * ((-1 : ZMod p)^r * (r.factorial : ZMod p)⁻¹))

end BellStirling

namespace BellStirling
variable {p : ℕ} [Fact p.Prime]

def der (r : ℕ) : ZMod p :=
  (r.factorial : ZMod p) *
    ∑ k ∈ range (r+1), (-1 : ZMod p)^k * (k.factorial : ZMod p)⁻¹

lemma der_zero : der (p := p) 0 = 1 := by simp [der]

lemma der_succ (r : ℕ) (hr : r+1 < p) :
    der (p := p) (r+1) = ((r+1 : ℕ) : ZMod p) * der r + (-1 : ZMod p)^(r+1) := by
  unfold der
  rw [Finset.sum_range_succ, mul_add]
  have h := factorial_ne_zero (p := p) hr
  have he : ((r+1).factorial : ZMod p) *
      ((-1 : ZMod p)^(r+1) * ((r+1).factorial : ZMod p)⁻¹) =
      (-1 : ZMod p)^(r+1) := by
    rw [mul_comm ((-1 : ZMod p)^(r+1)), ← mul_assoc, mul_inv_cancel₀ h, one_mul]
  rw [he, Nat.factorial_succ, Nat.cast_mul, mul_assoc]

theorem bell_scaled_formula (n : ℕ) (hn : n < p) :
    (n.factorial : ZMod p) * (Nat.bell n : ZMod p) =
      ∑ r ∈ range (n+1), (n.choose r : ZMod p) * ((n-r : ℕ) : ZMod p)^n * der r := by
  rw [bell_mod_formula n hn, Finset.mul_sum]
  calc
    _ = ∑ j ∈ range (n+1), (n.choose (n-j) : ZMod p) * (j : ZMod p)^n * der (n-j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ n := by simpa using hj
      have hc := congrArg (fun z : ℕ => (z : ZMod p)) (Nat.choose_mul_factorial_mul_factorial hj')
      push_cast at hc
      rw [← hc, Nat.choose_symm hj']
      unfold der
      have hj0 := factorial_ne_zero (p := p) (lt_of_le_of_lt hj' hn)
      field_simp [hj0]
    _ = _ := by
      have h := Finset.sum_range_reflect
        (fun r => (n.choose r : ZMod p) * ((n-r : ℕ) : ZMod p)^n * der r) (n+1)
      simp only [Nat.add_sub_cancel] at h
      rw [← h]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j ≤ n := by simpa using hj
      rw [Nat.sub_sub_self hj']

end BellStirling

namespace BellStirling

def fastPow {R : Type*} [Monoid R] (a : R) (e : ℕ) : ℕ → R
  | 0 => 1
  | fuel+1 =>
      let b := fastPow (a*a) (e/2) fuel
      if e % 2 = 0 then b else a*b

lemma fastPow_eq {R : Type*} [CommMonoid R] (a : R) (e fuel : ℕ)
    (he : e < 2^fuel) : fastPow a e fuel = a^e := by
  induction fuel generalizing a e with
  | zero =>
    have : e = 0 := by simpa using he
    subst e
    simp [fastPow]
  | succ f ih =>
    have hdiv : e/2 < 2^f := by
      rw [pow_succ] at he
      omega
    rw [fastPow, ih _ _ hdiv]
    rw [← pow_two, ← pow_mul]
    have h := Nat.mod_add_div e 2
    split
    · have heq : 2*(e/2) = e := by omega
      rw [heq]
    · have heq : 1+2*(e/2) = e := by omega
      conv_rhs => rw [← heq, pow_add, pow_one]

variable {p : ℕ} [Fact p.Prime]

def term (n r : ℕ) : ZMod p :=
  (n.choose r : ZMod p) * ((n-r : ℕ) : ZMod p)^n * der r

abbrev State (p : ℕ) := ZMod p × ZMod p × ZMod p

def step (n r fuel : ℕ) (s : State p) : State p :=
  (s.1 * ((n-r : ℕ) : ZMod p) / ((r+1 : ℕ) : ZMod p),
   ((r+1 : ℕ) : ZMod p) * s.2.1 + (if (r+1)%2=0 then 1 else -1),
   s.2.2 + s.1 * fastPow ((n-r : ℕ) : ZMod p) n fuel * s.2.1)

def invariant (n r : ℕ) (s : State p) : Prop :=
  s.1 = (n.choose r : ZMod p) ∧ s.2.1 = der r ∧
  s.2.2 = ∑ k ∈ range r, term n k

lemma sign_eq (r : ℕ) :
    (if r%2=0 then (1:ZMod p) else -1) = (-1 : ZMod p)^r := by
  have h := Nat.mod_add_div r 2
  have hn : (-1 : ZMod p)^2 = 1 := by ring
  split
  · have heq : r = 2*(r/2) := by omega
    conv_rhs => rw [heq, pow_mul, hn, one_pow]
  · have heq : r = 1+2*(r/2) := by omega
    conv_rhs => rw [heq, pow_add, pow_mul, hn, one_pow, pow_one, mul_one]

lemma step_sound (n r fuel : ℕ) (hr : r+1 < p) (hf : n < 2^fuel)
    (s : State p) (hs : invariant n r s) : invariant n (r+1) (step n r fuel s) := by
  rcases hs with ⟨hc, hd, ha⟩
  have hne : (((r+1 : ℕ) : ZMod p)) ≠ 0 := by
    intro h
    have hh := (ZMod.natCast_eq_zero_iff _ _).mp h
    exact (not_le_of_gt hr) (Nat.le_of_dvd (by omega) hh)
  have hc' := congrArg (fun z : ℕ => (z : ZMod p)) (Nat.choose_succ_right_eq n r)
  push_cast at hc'
  change _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · change s.1 * ((n-r : ℕ) : ZMod p) / ((r+1 : ℕ) : ZMod p) = _
    rw [hc, div_eq_iff hne]
    simpa only [Nat.cast_add, Nat.cast_one] using hc'.symm
  · change ((r+1 : ℕ) : ZMod p)*s.2.1 + (if (r+1)%2=0 then 1 else -1) = _
    rw [hd, sign_eq, der_succ r hr]
  · change s.2.2 + s.1 * fastPow ((n-r : ℕ) : ZMod p) n fuel * s.2.1 = _
    rw [ha, hc, hd, fastPow_eq _ _ _ hf, Finset.sum_range_succ, term]

def run (n fuel start : ℕ) : ℕ → State p → State p
  | 0, s => s
  | len+1, s => run n fuel (start+1) len (step n start fuel s)

lemma run_sound (n fuel start len : ℕ) (hbound : start+len < p)
    (hf : n < 2^fuel) (s : State p) (hs : invariant n start s) :
    invariant n (start+len) (run n fuel start len s) := by
  induction len generalizing start s with
  | zero => simpa [run] using hs
  | succ l ih =>
    rw [run]
    have hstep := step_sound n start fuel (by omega) hf s hs
    have h := ih (start+1) (by omega) _ hstep
    rwa [show start+1+l = start+(l+1) by omega] at h

lemma init_sound (n : ℕ) : invariant (p := p) n 0 (1,1,0) := by
  simp [invariant, der_zero]

end BellStirling
namespace BellStirling
local instance : Fact (Nat.Prime 367597) := ⟨by norm_num⟩
private theorem cert0 : invariant 62700 0 ((1,1,0) : State 367597) := init_sound 62700
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert1 : invariant 62700 1000 ((9544,8624,23229) : State 367597) := by
  have h := run_sound 62700 16 0 1000 (p := 367597) (by decide) (by decide) (1,1,0) cert0
  have e : run 62700 16 0 1000 ((1,1,0) : State 367597) = (9544,8624,23229) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert2 : invariant 62700 2000 ((284349,314634,285005) : State 367597) := by
  have h := run_sound 62700 16 1000 1000 (p := 367597) (by decide) (by decide) (9544,8624,23229) cert1
  have e : run 62700 16 1000 1000 ((9544,8624,23229) : State 367597) = (284349,314634,285005) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert3 : invariant 62700 3000 ((236976,340169,295375) : State 367597) := by
  have h := run_sound 62700 16 2000 1000 (p := 367597) (by decide) (by decide) (284349,314634,285005) cert2
  have e : run 62700 16 2000 1000 ((284349,314634,285005) : State 367597) = (236976,340169,295375) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert4 : invariant 62700 4000 ((72155,188185,280829) : State 367597) := by
  have h := run_sound 62700 16 3000 1000 (p := 367597) (by decide) (by decide) (236976,340169,295375) cert3
  have e : run 62700 16 3000 1000 ((236976,340169,295375) : State 367597) = (72155,188185,280829) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert5 : invariant 62700 5000 ((129531,132515,227959) : State 367597) := by
  have h := run_sound 62700 16 4000 1000 (p := 367597) (by decide) (by decide) (72155,188185,280829) cert4
  have e : run 62700 16 4000 1000 ((72155,188185,280829) : State 367597) = (129531,132515,227959) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert6 : invariant 62700 6000 ((28907,29844,175145) : State 367597) := by
  have h := run_sound 62700 16 5000 1000 (p := 367597) (by decide) (by decide) (129531,132515,227959) cert5
  have e : run 62700 16 5000 1000 ((129531,132515,227959) : State 367597) = (28907,29844,175145) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert7 : invariant 62700 7000 ((316221,83872,110891) : State 367597) := by
  have h := run_sound 62700 16 6000 1000 (p := 367597) (by decide) (by decide) (28907,29844,175145) cert6
  have e : run 62700 16 6000 1000 ((28907,29844,175145) : State 367597) = (316221,83872,110891) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert8 : invariant 62700 8000 ((181071,200620,235277) : State 367597) := by
  have h := run_sound 62700 16 7000 1000 (p := 367597) (by decide) (by decide) (316221,83872,110891) cert7
  have e : run 62700 16 7000 1000 ((316221,83872,110891) : State 367597) = (181071,200620,235277) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert9 : invariant 62700 9000 ((132702,190154,277194) : State 367597) := by
  have h := run_sound 62700 16 8000 1000 (p := 367597) (by decide) (by decide) (181071,200620,235277) cert8
  have e : run 62700 16 8000 1000 ((181071,200620,235277) : State 367597) = (132702,190154,277194) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert10 : invariant 62700 10000 ((293240,341899,268451) : State 367597) := by
  have h := run_sound 62700 16 9000 1000 (p := 367597) (by decide) (by decide) (132702,190154,277194) cert9
  have e : run 62700 16 9000 1000 ((132702,190154,277194) : State 367597) = (293240,341899,268451) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert11 : invariant 62700 11000 ((116601,227672,253638) : State 367597) := by
  have h := run_sound 62700 16 10000 1000 (p := 367597) (by decide) (by decide) (293240,341899,268451) cert10
  have e : run 62700 16 10000 1000 ((293240,341899,268451) : State 367597) = (116601,227672,253638) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert12 : invariant 62700 12000 ((53014,48786,181427) : State 367597) := by
  have h := run_sound 62700 16 11000 1000 (p := 367597) (by decide) (by decide) (116601,227672,253638) cert11
  have e : run 62700 16 11000 1000 ((116601,227672,253638) : State 367597) = (53014,48786,181427) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert13 : invariant 62700 13000 ((29931,55161,357428) : State 367597) := by
  have h := run_sound 62700 16 12000 1000 (p := 367597) (by decide) (by decide) (53014,48786,181427) cert12
  have e : run 62700 16 12000 1000 ((53014,48786,181427) : State 367597) = (29931,55161,357428) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert14 : invariant 62700 14000 ((298347,89328,98665) : State 367597) := by
  have h := run_sound 62700 16 13000 1000 (p := 367597) (by decide) (by decide) (29931,55161,357428) cert13
  have e : run 62700 16 13000 1000 ((29931,55161,357428) : State 367597) = (298347,89328,98665) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert15 : invariant 62700 15000 ((167847,316848,36995) : State 367597) := by
  have h := run_sound 62700 16 14000 1000 (p := 367597) (by decide) (by decide) (298347,89328,98665) cert14
  have e : run 62700 16 14000 1000 ((298347,89328,98665) : State 367597) = (167847,316848,36995) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert16 : invariant 62700 16000 ((236014,284665,202829) : State 367597) := by
  have h := run_sound 62700 16 15000 1000 (p := 367597) (by decide) (by decide) (167847,316848,36995) cert15
  have e : run 62700 16 15000 1000 ((167847,316848,36995) : State 367597) = (236014,284665,202829) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert17 : invariant 62700 17000 ((242063,141723,251598) : State 367597) := by
  have h := run_sound 62700 16 16000 1000 (p := 367597) (by decide) (by decide) (236014,284665,202829) cert16
  have e : run 62700 16 16000 1000 ((236014,284665,202829) : State 367597) = (242063,141723,251598) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert18 : invariant 62700 18000 ((244189,148344,347197) : State 367597) := by
  have h := run_sound 62700 16 17000 1000 (p := 367597) (by decide) (by decide) (242063,141723,251598) cert17
  have e : run 62700 16 17000 1000 ((242063,141723,251598) : State 367597) = (244189,148344,347197) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert19 : invariant 62700 19000 ((136974,309536,124825) : State 367597) := by
  have h := run_sound 62700 16 18000 1000 (p := 367597) (by decide) (by decide) (244189,148344,347197) cert18
  have e : run 62700 16 18000 1000 ((244189,148344,347197) : State 367597) = (136974,309536,124825) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert20 : invariant 62700 20000 ((50391,79929,324601) : State 367597) := by
  have h := run_sound 62700 16 19000 1000 (p := 367597) (by decide) (by decide) (136974,309536,124825) cert19
  have e : run 62700 16 19000 1000 ((136974,309536,124825) : State 367597) = (50391,79929,324601) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert21 : invariant 62700 21000 ((171380,118300,182118) : State 367597) := by
  have h := run_sound 62700 16 20000 1000 (p := 367597) (by decide) (by decide) (50391,79929,324601) cert20
  have e : run 62700 16 20000 1000 ((50391,79929,324601) : State 367597) = (171380,118300,182118) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert22 : invariant 62700 22000 ((28941,311712,262325) : State 367597) := by
  have h := run_sound 62700 16 21000 1000 (p := 367597) (by decide) (by decide) (171380,118300,182118) cert21
  have e : run 62700 16 21000 1000 ((171380,118300,182118) : State 367597) = (28941,311712,262325) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert23 : invariant 62700 23000 ((185340,204132,119583) : State 367597) := by
  have h := run_sound 62700 16 22000 1000 (p := 367597) (by decide) (by decide) (28941,311712,262325) cert22
  have e : run 62700 16 22000 1000 ((28941,311712,262325) : State 367597) = (185340,204132,119583) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert24 : invariant 62700 24000 ((312647,308989,235874) : State 367597) := by
  have h := run_sound 62700 16 23000 1000 (p := 367597) (by decide) (by decide) (185340,204132,119583) cert23
  have e : run 62700 16 23000 1000 ((185340,204132,119583) : State 367597) = (312647,308989,235874) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert25 : invariant 62700 25000 ((54350,86591,337496) : State 367597) := by
  have h := run_sound 62700 16 24000 1000 (p := 367597) (by decide) (by decide) (312647,308989,235874) cert24
  have e : run 62700 16 24000 1000 ((312647,308989,235874) : State 367597) = (54350,86591,337496) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert26 : invariant 62700 26000 ((204204,47382,197218) : State 367597) := by
  have h := run_sound 62700 16 25000 1000 (p := 367597) (by decide) (by decide) (54350,86591,337496) cert25
  have e : run 62700 16 25000 1000 ((54350,86591,337496) : State 367597) = (204204,47382,197218) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert27 : invariant 62700 27000 ((12109,264921,177807) : State 367597) := by
  have h := run_sound 62700 16 26000 1000 (p := 367597) (by decide) (by decide) (204204,47382,197218) cert26
  have e : run 62700 16 26000 1000 ((204204,47382,197218) : State 367597) = (12109,264921,177807) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert28 : invariant 62700 28000 ((292257,288281,26030) : State 367597) := by
  have h := run_sound 62700 16 27000 1000 (p := 367597) (by decide) (by decide) (12109,264921,177807) cert27
  have e : run 62700 16 27000 1000 ((12109,264921,177807) : State 367597) = (292257,288281,26030) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert29 : invariant 62700 29000 ((267507,81455,1399) : State 367597) := by
  have h := run_sound 62700 16 28000 1000 (p := 367597) (by decide) (by decide) (292257,288281,26030) cert28
  have e : run 62700 16 28000 1000 ((292257,288281,26030) : State 367597) = (267507,81455,1399) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert30 : invariant 62700 30000 ((48188,141734,103427) : State 367597) := by
  have h := run_sound 62700 16 29000 1000 (p := 367597) (by decide) (by decide) (267507,81455,1399) cert29
  have e : run 62700 16 29000 1000 ((267507,81455,1399) : State 367597) = (48188,141734,103427) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert31 : invariant 62700 31000 ((295436,168684,322808) : State 367597) := by
  have h := run_sound 62700 16 30000 1000 (p := 367597) (by decide) (by decide) (48188,141734,103427) cert30
  have e : run 62700 16 30000 1000 ((48188,141734,103427) : State 367597) = (295436,168684,322808) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert32 : invariant 62700 32000 ((159214,306706,43095) : State 367597) := by
  have h := run_sound 62700 16 31000 1000 (p := 367597) (by decide) (by decide) (295436,168684,322808) cert31
  have e : run 62700 16 31000 1000 ((295436,168684,322808) : State 367597) = (159214,306706,43095) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert33 : invariant 62700 33000 ((252700,150431,65356) : State 367597) := by
  have h := run_sound 62700 16 32000 1000 (p := 367597) (by decide) (by decide) (159214,306706,43095) cert32
  have e : run 62700 16 32000 1000 ((159214,306706,43095) : State 367597) = (252700,150431,65356) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert34 : invariant 62700 34000 ((33986,117585,264411) : State 367597) := by
  have h := run_sound 62700 16 33000 1000 (p := 367597) (by decide) (by decide) (252700,150431,65356) cert33
  have e : run 62700 16 33000 1000 ((252700,150431,65356) : State 367597) = (33986,117585,264411) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert35 : invariant 62700 35000 ((201302,341475,215076) : State 367597) := by
  have h := run_sound 62700 16 34000 1000 (p := 367597) (by decide) (by decide) (33986,117585,264411) cert34
  have e : run 62700 16 34000 1000 ((33986,117585,264411) : State 367597) = (201302,341475,215076) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert36 : invariant 62700 36000 ((106614,213283,158558) : State 367597) := by
  have h := run_sound 62700 16 35000 1000 (p := 367597) (by decide) (by decide) (201302,341475,215076) cert35
  have e : run 62700 16 35000 1000 ((201302,341475,215076) : State 367597) = (106614,213283,158558) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert37 : invariant 62700 37000 ((3804,57353,92022) : State 367597) := by
  have h := run_sound 62700 16 36000 1000 (p := 367597) (by decide) (by decide) (106614,213283,158558) cert36
  have e : run 62700 16 36000 1000 ((106614,213283,158558) : State 367597) = (3804,57353,92022) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert38 : invariant 62700 38000 ((358319,280340,366763) : State 367597) := by
  have h := run_sound 62700 16 37000 1000 (p := 367597) (by decide) (by decide) (3804,57353,92022) cert37
  have e : run 62700 16 37000 1000 ((3804,57353,92022) : State 367597) = (358319,280340,366763) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert39 : invariant 62700 39000 ((344808,220259,103098) : State 367597) := by
  have h := run_sound 62700 16 38000 1000 (p := 367597) (by decide) (by decide) (358319,280340,366763) cert38
  have e : run 62700 16 38000 1000 ((358319,280340,366763) : State 367597) = (344808,220259,103098) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert40 : invariant 62700 40000 ((348258,117091,5262) : State 367597) := by
  have h := run_sound 62700 16 39000 1000 (p := 367597) (by decide) (by decide) (344808,220259,103098) cert39
  have e : run 62700 16 39000 1000 ((344808,220259,103098) : State 367597) = (348258,117091,5262) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert41 : invariant 62700 41000 ((27378,143237,128856) : State 367597) := by
  have h := run_sound 62700 16 40000 1000 (p := 367597) (by decide) (by decide) (348258,117091,5262) cert40
  have e : run 62700 16 40000 1000 ((348258,117091,5262) : State 367597) = (27378,143237,128856) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert42 : invariant 62700 42000 ((214094,192705,153588) : State 367597) := by
  have h := run_sound 62700 16 41000 1000 (p := 367597) (by decide) (by decide) (27378,143237,128856) cert41
  have e : run 62700 16 41000 1000 ((27378,143237,128856) : State 367597) = (214094,192705,153588) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert43 : invariant 62700 43000 ((116750,149892,63563) : State 367597) := by
  have h := run_sound 62700 16 42000 1000 (p := 367597) (by decide) (by decide) (214094,192705,153588) cert42
  have e : run 62700 16 42000 1000 ((214094,192705,153588) : State 367597) = (116750,149892,63563) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert44 : invariant 62700 44000 ((15624,314512,294382) : State 367597) := by
  have h := run_sound 62700 16 43000 1000 (p := 367597) (by decide) (by decide) (116750,149892,63563) cert43
  have e : run 62700 16 43000 1000 ((116750,149892,63563) : State 367597) = (15624,314512,294382) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert45 : invariant 62700 45000 ((343273,3654,723) : State 367597) := by
  have h := run_sound 62700 16 44000 1000 (p := 367597) (by decide) (by decide) (15624,314512,294382) cert44
  have e : run 62700 16 44000 1000 ((15624,314512,294382) : State 367597) = (343273,3654,723) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert46 : invariant 62700 46000 ((114678,124694,239716) : State 367597) := by
  have h := run_sound 62700 16 45000 1000 (p := 367597) (by decide) (by decide) (343273,3654,723) cert45
  have e : run 62700 16 45000 1000 ((343273,3654,723) : State 367597) = (114678,124694,239716) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert47 : invariant 62700 47000 ((328234,69421,82201) : State 367597) := by
  have h := run_sound 62700 16 46000 1000 (p := 367597) (by decide) (by decide) (114678,124694,239716) cert46
  have e : run 62700 16 46000 1000 ((114678,124694,239716) : State 367597) = (328234,69421,82201) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert48 : invariant 62700 48000 ((122168,163765,145051) : State 367597) := by
  have h := run_sound 62700 16 47000 1000 (p := 367597) (by decide) (by decide) (328234,69421,82201) cert47
  have e : run 62700 16 47000 1000 ((328234,69421,82201) : State 367597) = (122168,163765,145051) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert49 : invariant 62700 49000 ((186800,118920,320745) : State 367597) := by
  have h := run_sound 62700 16 48000 1000 (p := 367597) (by decide) (by decide) (122168,163765,145051) cert48
  have e : run 62700 16 48000 1000 ((122168,163765,145051) : State 367597) = (186800,118920,320745) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert50 : invariant 62700 50000 ((139345,271688,161299) : State 367597) := by
  have h := run_sound 62700 16 49000 1000 (p := 367597) (by decide) (by decide) (186800,118920,320745) cert49
  have e : run 62700 16 49000 1000 ((186800,118920,320745) : State 367597) = (139345,271688,161299) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert51 : invariant 62700 51000 ((220466,166815,227509) : State 367597) := by
  have h := run_sound 62700 16 50000 1000 (p := 367597) (by decide) (by decide) (139345,271688,161299) cert50
  have e : run 62700 16 50000 1000 ((139345,271688,161299) : State 367597) = (220466,166815,227509) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert52 : invariant 62700 52000 ((107250,128493,51434) : State 367597) := by
  have h := run_sound 62700 16 51000 1000 (p := 367597) (by decide) (by decide) (220466,166815,227509) cert51
  have e : run 62700 16 51000 1000 ((220466,166815,227509) : State 367597) = (107250,128493,51434) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert53 : invariant 62700 53000 ((333915,92343,27134) : State 367597) := by
  have h := run_sound 62700 16 52000 1000 (p := 367597) (by decide) (by decide) (107250,128493,51434) cert52
  have e : run 62700 16 52000 1000 ((107250,128493,51434) : State 367597) = (333915,92343,27134) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert54 : invariant 62700 54000 ((95002,110880,336767) : State 367597) := by
  have h := run_sound 62700 16 53000 1000 (p := 367597) (by decide) (by decide) (333915,92343,27134) cert53
  have e : run 62700 16 53000 1000 ((333915,92343,27134) : State 367597) = (95002,110880,336767) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert55 : invariant 62700 55000 ((263445,247260,166476) : State 367597) := by
  have h := run_sound 62700 16 54000 1000 (p := 367597) (by decide) (by decide) (95002,110880,336767) cert54
  have e : run 62700 16 54000 1000 ((95002,110880,336767) : State 367597) = (263445,247260,166476) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert56 : invariant 62700 56000 ((109086,233672,248754) : State 367597) := by
  have h := run_sound 62700 16 55000 1000 (p := 367597) (by decide) (by decide) (263445,247260,166476) cert55
  have e : run 62700 16 55000 1000 ((263445,247260,166476) : State 367597) = (109086,233672,248754) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert57 : invariant 62700 57000 ((292648,175772,261013) : State 367597) := by
  have h := run_sound 62700 16 56000 1000 (p := 367597) (by decide) (by decide) (109086,233672,248754) cert56
  have e : run 62700 16 56000 1000 ((109086,233672,248754) : State 367597) = (292648,175772,261013) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert58 : invariant 62700 58000 ((85560,185676,294319) : State 367597) := by
  have h := run_sound 62700 16 57000 1000 (p := 367597) (by decide) (by decide) (292648,175772,261013) cert57
  have e : run 62700 16 57000 1000 ((292648,175772,261013) : State 367597) = (85560,185676,294319) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert59 : invariant 62700 59000 ((177349,280035,173129) : State 367597) := by
  have h := run_sound 62700 16 58000 1000 (p := 367597) (by decide) (by decide) (85560,185676,294319) cert58
  have e : run 62700 16 58000 1000 ((85560,185676,294319) : State 367597) = (177349,280035,173129) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert60 : invariant 62700 60000 ((266073,170344,130455) : State 367597) := by
  have h := run_sound 62700 16 59000 1000 (p := 367597) (by decide) (by decide) (177349,280035,173129) cert59
  have e : run 62700 16 59000 1000 ((177349,280035,173129) : State 367597) = (266073,170344,130455) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert61 : invariant 62700 61000 ((11594,269465,271667) : State 367597) := by
  have h := run_sound 62700 16 60000 1000 (p := 367597) (by decide) (by decide) (266073,170344,130455) cert60
  have e : run 62700 16 60000 1000 ((266073,170344,130455) : State 367597) = (11594,269465,271667) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert62 : invariant 62700 62000 ((40304,65439,222622) : State 367597) := by
  have h := run_sound 62700 16 61000 1000 (p := 367597) (by decide) (by decide) (11594,269465,271667) cert61
  have e : run 62700 16 61000 1000 ((11594,269465,271667) : State 367597) = (40304,65439,222622) := by decide +kernel
  rw [e] at h
  exact h
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert63 : invariant 62700 62701 ((0,251302,0) : State 367597) := by
  have h := run_sound 62700 16 62000 701 (p := 367597) (by decide) (by decide) (40304,65439,222622) cert62
  have e : run 62700 16 62000 701 ((40304,65439,222622) : State 367597) = (0,251302,0) := by decide +kernel
  rw [e] at h
  exact h
theorem bell_counterexample : 367597 ∣ Nat.bell 62700 := by
  have h := (cert63).2.2
  change (0 : ZMod 367597) = ∑ k ∈ range 62701, term 62700 k at h
  have hs := bell_scaled_formula (p := 367597) 62700 (by decide)
  change (Nat.factorial 62700 : ZMod 367597) * (Nat.bell 62700 : ZMod 367597) = ∑ r ∈ range 62701, term 62700 r at hs
  rw [← h] at hs
  have hz := (mul_eq_zero.mp hs).resolve_left (factorial_ne_zero (p := 367597) (by decide))
  exact (ZMod.natCast_eq_zero_iff _ _).mp hz
end BellStirling


open Finset
namespace PrimeLegendre

def good (ps : List ℕ) (k : ℕ) : Prop := ∀ q ∈ ps, ¬ q ∣ k

noncomputable def roughSet (ps : List ℕ) (x : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 x).filter (good ps)

lemma mem_roughSet {ps : List ℕ} {x k : ℕ} :
    k ∈ roughSet ps x ↔ 1 ≤ k ∧ k ≤ x ∧ good ps k := by
  classical
  simp [roughSet, and_assoc]

lemma good_cons (p : ℕ) (ps : List ℕ) (k : ℕ) :
    good (p::ps) k ↔ ¬ p ∣ k ∧ good ps k := by
  simp [good]

lemma good_mul {ps : List ℕ} {p k : ℕ}
    (hp : p.Prime) (hps : ∀ q ∈ ps, q.Prime) (hnot : p ∉ ps) :
    good ps (k*p) ↔ good ps k := by
  unfold good
  constructor
  · intro h q hq hdiv
    exact h q hq ((hps q hq).dvd_mul.mpr (Or.inl hdiv))
  · intro h q hq hdiv
    rcases (hps q hq).dvd_mul.mp hdiv with hdiv | hdiv
    · exact h q hq hdiv
    · have heq := (Nat.prime_dvd_prime_iff_eq (hps q hq) hp).mp hdiv
      exact hnot (heq ▸ hq)

lemma rough_rec (x p : ℕ) (ps : List ℕ)
    (hp : p.Prime) (hps : ∀ q ∈ ps, q.Prime) (hnot : p ∉ ps) :
    (roughSet (p::ps) x).card = (roughSet ps x).card - (roughSet ps (x/p)).card := by
  classical
  have he : roughSet (p::ps) x = (roughSet ps x).filter (fun k => ¬ p ∣ k) := by
    ext k
    simp [mem_roughSet, good_cons]
    tauto
  have hc : ((roughSet ps x).filter (fun k => p ∣ k)).card =
      (roughSet ps (x/p)).card := by
    symm
    apply Finset.card_bij (fun k _ => k*p)
    · intro k hk
      obtain ⟨hk1,hkx,hgood⟩ := mem_roughSet.mp hk
      rw [Finset.mem_filter, mem_roughSet]
      exact ⟨⟨by exact Nat.one_le_of_lt (Nat.mul_pos (by omega) hp.pos), (Nat.le_div_iff_mul_le hp.pos).mp hkx,
        (good_mul hp hps hnot).mpr hgood⟩, dvd_mul_left p k⟩
    · intro a ha b hb hab
      exact Nat.eq_of_mul_eq_mul_right hp.pos hab
    · intro k hk
      obtain ⟨hk,hdiv⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1,hkx,hgood⟩ := mem_roughSet.mp hk
      have heq := Nat.div_mul_cancel hdiv
      refine ⟨k/p, mem_roughSet.mpr ⟨?_,?_,?_⟩, heq⟩
      · by_contra! h
        have : k/p = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
        rw [this, zero_mul] at heq
        omega
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by rw [heq]; exact hkx)
      · apply (good_mul hp hps hnot).mp
        simpa [heq] using hgood
  have hh := Finset.card_filter_add_card_filter_not (s := roughSet ps x) (fun k => p ∣ k)
  rw [hc, ← he] at hh
  omega

def phi (x : ℕ) : List ℕ → ℕ
  | [] => x
  | p::ps => if x ≤ 1 then x else
    if x < p then phi x ps else phi x ps - phi (x/p) ps

lemma rough_small (ps : List ℕ) (x : ℕ) (hx : x ≤ 1)
    (hps : ∀ q ∈ ps, q.Prime) : (roughSet ps x).card = x := by
  classical
  have h : roughSet ps x = Icc 1 x := by
    ext k
    rw [mem_roughSet, mem_Icc]
    constructor
    · tauto
    · rintro ⟨hk1,hkx⟩
      refine ⟨hk1,hkx,?_⟩
      intro q hq hd
      have := (hps q hq).two_le
      have := Nat.le_of_dvd (by omega : 0 < k) hd
      omega
  rw [h]
  simp

theorem phi_eq (ps : List ℕ) (x : ℕ) (hn : ps.Nodup)
    (hps : ∀ q ∈ ps, q.Prime) : phi x ps = (roughSet ps x).card := by
  induction ps generalizing x with
  | nil =>
    classical
    rw [phi]
    have he : roughSet [] x = Icc 1 x := by ext k; simp [mem_roughSet, good]
    rw [he]
    simp
  | cons p ps ih =>
    have hp : p.Prime := hps p (by simp)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (by simp [hq])
    have hn' := List.nodup_cons.mp hn
    rw [phi]
    split
    · exact (rough_small _ _ (by assumption) hps).symm
    · split
      · have hx : x < p := by assumption
        have h : roughSet (p::ps) x = roughSet ps x := by
          ext k
          rw [mem_roughSet, mem_roughSet, good_cons]
          constructor
          · tauto
          · rintro ⟨hk1,hkx,hgood⟩
            refine ⟨hk1,hkx,?_,hgood⟩
            intro hd
            have := Nat.le_of_dvd (by omega : 0 < k) hd
            omega
        rw [h, ih x hn'.2 hps']
      · rw [ih x hn'.2 hps', ih (x/p) hn'.2 hps',
          rough_rec x p ps hp hps' hn'.1]

end PrimeLegendre

namespace PrimeLegendre

def smallPrimes : List ℕ := [601, 599, 593, 587, 577, 571, 569, 563, 557, 547, 541, 523, 521, 509, 503, 499, 491, 487, 479, 467, 463, 461, 457, 449, 443, 439, 433, 431, 421, 419, 409, 401, 397, 389, 383, 379, 373, 367, 359, 353, 349, 347, 337, 331, 317, 313, 311, 307, 293, 283, 281, 277, 271, 269, 263, 257, 251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157, 151, 149, 139, 137, 131, 127, 113, 109, 107, 103, 101, 97, 89, 83, 79, 73, 71, 67, 61, 59, 53, 47, 43, 41, 37, 31, 29, 23, 19, 17, 13, 11, 7, 5, 3, 2]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma smallPrimes_eq : smallPrimes = ((List.range 607).filter (fun k => decide k.Prime)).reverse := by decide +kernel

lemma smallPrimes_mem (q : ℕ) : q ∈ smallPrimes ↔ q < 607 ∧ q.Prime := by
  rw [smallPrimes_eq]
  simp

lemma smallPrimes_nodup : smallPrimes.Nodup := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma phi_certificate : phi 367596 smallPrimes = 31240 := by decide +kernel

lemma smallPrimes_card : smallPrimes.toFinset.card = 110 := by decide +kernel

lemma rough_card : (roughSet smallPrimes 367596).card = 31240 := by
  rw [← phi_eq smallPrimes 367596 smallPrimes_nodup (fun q hq => ((smallPrimes_mem q).mp hq).2)]
  exact phi_certificate

lemma rough_iff (k : ℕ) (hk : k ≤ 367596) (hk1 : 1 ≤ k) :
    good smallPrimes k ↔ k = 1 ∨ (k.Prime ∧ 607 ≤ k) := by
  constructor
  · intro hg
    by_cases h1 : k = 1
    · exact Or.inl h1
    · right
      have hp : k.Prime := by
        by_contra hn
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < k) hn
        have hm : k.minFac < 607 := by
          by_contra! h
          have hh : 607^2 ≤ k.minFac^2 := Nat.pow_le_pow_left h 2
          omega
        have hmp := Nat.minFac_prime h1
        exact hg k.minFac ((smallPrimes_mem _).mpr ⟨hm,hmp⟩) (Nat.minFac_dvd k)
      refine ⟨hp,?_⟩
      by_contra! h
      exact hg k ((smallPrimes_mem _).mpr ⟨h,hp⟩) (dvd_refl k)
  · rintro (rfl | ⟨hp,hk'⟩) q hq hd
    · exact ((smallPrimes_mem q).mp hq).2.not_dvd_one hd
    · have hq' := (smallPrimes_mem q).mp hq
      have he := (Nat.prime_dvd_prime_iff_eq hq'.2 hp).mp hd
      omega

theorem prime_count_certificate : Nat.count Nat.Prime 367597 = 31349 := by
  classical
  let primes := (range 367597).filter Nat.Prime
  have he : roughSet smallPrimes 367596 ∪ smallPrimes.toFinset = insert 1 primes := by
    ext k
    simp only [Finset.mem_union, mem_roughSet, List.mem_toFinset, smallPrimes_mem, Finset.mem_insert,
      primes, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro (⟨hk1,hk2,hg⟩ | ⟨hsmall,hp⟩)
      · rcases (rough_iff k hk2 hk1).mp hg with h | ⟨hp,_⟩
        · exact Or.inl h
        · exact Or.inr ⟨by omega,hp⟩
      · exact Or.inr ⟨by omega,hp⟩
    · rintro (rfl | ⟨hk,hp⟩)
      · exact Or.inl ⟨by decide,by decide,(rough_iff 1 (by decide) (by decide)).mpr (Or.inl rfl)⟩
      · by_cases hsmall : k < 607
        · exact Or.inr ⟨hsmall,hp⟩
        · have hk1 := hp.two_le
          exact Or.inl ⟨by omega,by omega,(rough_iff k (by omega) (by omega)).mpr (Or.inr ⟨hp,by omega⟩)⟩
  have hd : Disjoint (roughSet smallPrimes 367596) smallPrimes.toFinset := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    have h := mem_roughSet.mp hk
    have h' := (smallPrimes_mem k).mp (List.mem_toFinset.mp hk')
    exact h.2.2 k (List.mem_toFinset.mp hk') (dvd_refl k)
  have hc := congrArg Finset.card he
  rw [Finset.card_union_of_disjoint hd, rough_card, smallPrimes_card, Finset.card_insert_of_notMem] at hc
  · rw [Nat.count_eq_card_filter_range]
    change primes.card = 31349
    omega
  · simp [primes, Nat.not_prime_one]

theorem prime_index_certificate : Nat.nth Nat.Prime (31350-1) = 367597 := by
  have hp : Nat.Prime 367597 := by norm_num
  have h := Nat.nth_count hp
  rw [prime_count_certificate] at h
  exact h

end PrimeLegendre

open Finset
noncomputable section
namespace BellAux
variable {α : Type*} [DecidableEq α]

theorem avoid_block_parts {s b : Finset α} (P : Finpartition s) (hb : b ∈ P.parts) :
    (P.avoid b).parts = P.parts.erase b := by
  ext t
  rw [Finpartition.mem_avoid, Finset.mem_erase]
  constructor
  · rintro ⟨d, hd, hn, rfl⟩
    have hne : d ≠ b := by
      intro h
      subst d
      exact hn le_rfl
    have hdis : Disjoint d b := P.disjoint hd hb hne
    rw [Finset.sdiff_eq_self_of_disjoint hdis]
    exact ⟨hne, hd⟩
  · rintro ⟨hne, ht⟩
    have hdis : Disjoint t b := P.disjoint ht hb hne
    refine ⟨t, ht, ?_, Finset.sdiff_eq_self_of_disjoint hdis⟩
    intro hle
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts ht
    exact Finset.disjoint_left.mp hdis hx (hle hx)

def blockIndex {s : Finset α} {a : α} (P : Finpartition s) :
    (s.erase a).powerset :=
  ⟨(P.part a).erase a, by
    rw [Finset.mem_powerset]
    intro x hx
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
      P.part_subset a (Finset.mem_erase.mp hx).2⟩⟩

theorem block_subset {s : Finset α} {a : α} (ha : a ∈ s)
    (u : (s.erase a).powerset) : insert a u.val ⊆ s := by
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | hx
  · exact ha
  · exact Finset.mem_of_mem_erase (Finset.mem_powerset.mp u.property hx)

def addBlock {s : Finset α} {a : α} (ha : a ∈ s)
    (u : (s.erase a).powerset) (Q : Finpartition (s \ insert a u.val)) :
    Finpartition s :=
  Q.extend (by simp) disjoint_sdiff_self_left
    (Finset.sdiff_union_of_subset (block_subset ha u))

theorem heq_parts {s t : Finset α} (P : Finpartition s) (Q : Finpartition t)
    (h : P.parts = Q.parts) : HEq P Q := by
  have hst : s = t := by rw [← P.sup_parts, ← Q.sup_parts, h]
  subst t
  exact heq_of_eq (Finpartition.ext h)

def blockEquiv (s : Finset α) (a : α) (ha : a ∈ s) :
    Finpartition s ≃ Σ u : (s.erase a).powerset, Finpartition (s \ insert a u.val) where
  toFun P := ⟨blockIndex P, P.avoid _⟩
  invFun x := addBlock ha x.1 x.2
  left_inv P := by
    have hb : P.part a ∈ P.parts := P.part_mem.mpr ha
    have hblock : insert a (blockIndex P : Finset α) = P.part a :=
      Finset.insert_erase (P.mem_part ha)
    apply Finpartition.ext
    simp only [addBlock, Finpartition.extend_parts]
    rw [hblock, avoid_block_parts P hb, Finset.insert_erase hb]
  right_inv x := by
    rcases x with ⟨u, Q⟩
    let P := addBlock ha u Q
    have hb : insert a u.val ∈ P.parts := by simp [P, addBlock]
    have hblock : P.part a = insert a u.val := P.part_eq_of_mem hb (by simp)
    have hu : a ∉ u.val := by
      intro hm
      exact Finset.notMem_erase a s (Finset.mem_powerset.mp u.property hm)
    have hfst : blockIndex P = u := by
      apply Subtype.ext
      change (P.part a).erase a = u.val
      rw [hblock, Finset.erase_insert hu]
    have hnot : insert a u.val ∉ Q.parts := by
      intro hm
      have hh := Q.le hm (Finset.mem_insert_self a u.val)
      simp at hh
    apply Sigma.ext
    · exact hfst
    · apply heq_parts
      change (P.avoid (insert a (blockIndex P : Finset α))).parts = Q.parts
      rw [hfst, avoid_block_parts P hb]
      simp [P, addBlock, hnot]

theorem card_eq_bell (s : Finset α) :
    Fintype.card (Finpartition s) = Nat.bell s.card := by
  induction hs : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases n with
    | zero =>
      have he : s = ∅ := Finset.card_eq_zero.mp hs
      subst s
      change Fintype.card (Finpartition (⊥ : Finset α)) = Nat.bell 0
      rw [Fintype.card_unique, Nat.bell_zero]
    | succ n =>
      have hne : s.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hne
      rw [Fintype.card_congr (blockEquiv s a ha), Fintype.card_sigma]
      have hterm (u : (s.erase a).powerset) :
          Fintype.card (Finpartition (s \ insert a u.val)) = Nat.bell (n - u.val.card) := by
        have hna : a ∉ u.val := by
          intro hm
          exact Finset.notMem_erase a s (Finset.mem_powerset.mp u.property hm)
        have hc : (s \ insert a u.val).card = n - u.val.card := by
          rw [Finset.card_sdiff_of_subset (block_subset ha u), Finset.card_insert_of_notMem hna, hs]
          omega
        rw [ih _ (by omega) _ rfl, hc]
      calc
        _ = ∑ u : (s.erase a).powerset, Nat.bell (n - u.val.card) := by
          exact Finset.sum_congr rfl fun u _ ↦ hterm u
        _ = ∑ u ∈ (s.erase a).powerset, Nat.bell (n - u.card) :=
          Finset.sum_coe_sort (s.erase a).powerset (fun u : Finset α ↦ Nat.bell (n - u.card))
        _ = Nat.bell (n+1) := by
          rw [Finset.sum_powerset_apply_card (fun k => Nat.bell (n-k)),
            Finset.card_erase_of_mem ha, hs, Nat.succ_sub_one, Nat.bell_succ,
            ← Nat.range_succ_eq_Iic]
          simp


theorem finite_card_eq_bell (n : ℕ) :
    Fintype.card (Finpartition (Finset.univ : Finset (Fin n))) = Nat.bell n := by
  rw [card_eq_bell, Finset.card_univ, Fintype.card_fin]
end BellAux

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a245595.main) := by
  intro h
  have hp := PrimeLegendre.prime_index_certificate
  have hb : OMA.S_oeis_a245595.bell (2*31350) = Nat.bell 62700 := by
    exact BellAux.finite_card_eq_bell 62700
  have hd : Nat.nth Nat.Prime (31350-1) ∣ OMA.S_oeis_a245595.bell (2*31350) := by
    rw [hp, hb]
    exact BellStirling.bell_counterexample
  exact h 31350 (by decide) hd
