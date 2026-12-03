import OMAStatements.S_oeis_a226135

-- Certificate: reduce to five digit-pair powers, enumerate unordered sums in packed lanes,
-- and stop at successively smaller decimal thresholds. All computations are kernel checked.

namespace PackedPowertrain

def B : Nat := 2^64
def pack : Nat → (Nat → Nat) → Nat
 | 0, _ => 0
 | k+1, f => f 0 + B * pack k (fun i => f (i+1))

theorem pack_congr (n : Nat) (f g : Nat → Nat)
    (h : ∀ i < n, f i = g i) : pack n f = pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack]
    rw [h 0 (Nat.zero_lt_succ n)]
    rw [ih (fun i => f (i+1)) (fun i => g (i+1))
      (fun i hi => h (i+1) (Nat.succ_lt_succ hi))]

theorem pack_add (n : Nat) (f g : Nat → Nat) :
    pack n f + pack n g = pack n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack, ← ih, Nat.mul_add]
    ac_rfl

theorem pack_mul (n c : Nat) (f : Nat → Nat) :
    c * pack n f = pack n (fun i => c * f i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    simp only [pack, ← ih, Nat.mul_add]
    ac_rfl

theorem pack_zero (n : Nat) : pack n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pack, ih]

theorem pack_sub (n : Nat) (f g : Nat → Nat) (h : ∀ i < n, g i ≤ f i) :
    pack n f - pack n g = pack n (fun i => f i - g i) := by
  have he := pack_congr n (fun i => (f i - g i) + g i) f
    (fun i hi => Nat.sub_add_cancel (h i hi))
  rw [← pack_add] at he
  omega

theorem B_pos : 0 < B := by decide
theorem pack_low (n : Nat) (f : Nat → Nat) (h : f 0 < B) :
    pack (n+1) f % B = f 0 := by
  simp [pack, Nat.mod_eq_of_lt h]

theorem pack_high (n : Nat) (f : Nat → Nat) (h : f 0 < B) :
    pack (n+1) f / B = pack n (fun i => f (i+1)) := by
  rw [pack, Nat.add_comm, Nat.mul_add_div B_pos, Nat.div_eq_of_lt h, Nat.add_zero]

theorem pack_and (n : Nat) (f g : Nat → Nat)
    (hf : ∀ i < n, f i < B) (hg : ∀ i < n, g i < B) :
    pack n f &&& pack n g = pack n (fun i => f i &&& g i) := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    have h0f := hf 0 (Nat.zero_lt_succ n)
    have h0g := hg 0 (Nat.zero_lt_succ n)
    have hh := ih (fun i => f (i+1)) (fun i => g (i+1))
      (fun i hi => hf (i+1) (Nat.succ_lt_succ hi))
      (fun i hi => hg (i+1) (Nat.succ_lt_succ hi))
    have hm : (pack (n+1) f &&& pack (n+1) g) % B = f 0 &&& g 0 := by
      change (pack (n+1) f &&& pack (n+1) g) % 2^64 = _
      rw [Nat.and_mod_two_pow]
      change pack (n+1) f % B &&& pack (n+1) g % B = _
      rw [pack_low n f h0f, pack_low n g h0g]
    have hd : (pack (n+1) f &&& pack (n+1) g) / B =
        pack n (fun i => f (i+1) &&& g (i+1)) := by
      change (pack (n+1) f &&& pack (n+1) g) / 2^64 = _
      rw [Nat.and_div_two_pow]
      change (pack (n+1) f / B) &&& (pack (n+1) g / B) = _
      rw [pack_high n f h0f, pack_high n g h0g, hh]
    have he := Nat.mod_add_div (pack (n+1) f &&& pack (n+1) g) B
    rw [hm, hd] at he
    exact he.symm

theorem pack_extract (n : Nat) (f : Nat → Nat)
    (hf : ∀ i < n, f i < B) :
    ∀ i < n, pack n f / B^i % B = f i := by
  induction n generalizing f with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    cases i with
    | zero => simpa using pack_low n f (hf 0 (Nat.zero_lt_succ n))
    | succ i =>
      rw [Nat.pow_succ, Nat.mul_comm (B^i) B, ← Nat.div_div_eq_div_mul,
        pack_high n f (hf 0 (Nat.zero_lt_succ n))]
      exact ih (fun j => f (j+1)) (fun j hj => hf (j+1) (Nat.succ_lt_succ hj)) i (Nat.lt_of_succ_lt_succ hi)


def mask (n : Nat) := ((1 <<< (64*n))-1)/(2^64-1)

theorem pack_one_aux (n : Nat) :
    (B-1)*pack n (fun _ => 1) + 1 = B^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack, Nat.pow_succ, ← ih]
    simp only [Nat.mul_add, Nat.add_mul]
    have h : (B-1)+1 = B := by decide
    rw [Nat.add_assoc]
    have he : (B-1)*B*pack n (fun _ => 1) =
        (B-1)*pack n (fun _ => 1)*B := by ac_rfl
    change (B-1)*1 + (B-1)*(B*pack n (fun _ => 1)) + 1 = _
    rw [Nat.mul_one, ← Nat.mul_assoc, he]
    omega

theorem mask_eq_pack (n : Nat) : mask n = pack n (fun _ => 1) := by
  unfold mask
  rw [Nat.one_shiftLeft, Nat.pow_mul]
  change (B^n-1)/(B-1) = _
  have h := pack_one_aux n
  have he : B^n-1=(B-1)*pack n (fun _ => 1) := by omega
  rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < B-1)]

theorem mask_mul (n c : Nat) :
    mask n * c = pack n (fun _ => c) := by
  rw [mask_eq_pack, Nat.mul_comm, pack_mul]
  simp

theorem and_mod_left (x y k : Nat) (hy : y < 2^k) :
    (x % 2^k) &&& y = x &&& y := by
  have hxy : x &&& y < 2^k := Nat.lt_of_le_of_lt Nat.and_le_right hy
  calc
    _ = (x % 2^k) &&& (y % 2^k) := by rw [Nat.mod_eq_of_lt hy]
    _ = (x &&& y) % 2^k := (Nat.and_mod_two_pow).symm
    _ = _ := Nat.mod_eq_of_lt hxy

theorem pack_shiftAnd (n s : Nat) (f g : Nat → Nat)
    (hs : s ≤ 64) (hf : ∀ i < n, f i < B)
    (hg : ∀ i < n, g i < 2^(64-s)) :
    (pack n f >>> s) &&& pack n g =
      pack n (fun i => (f i >>> s) &&& g i) := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    have h0f := hf 0 (Nat.zero_lt_succ n)
    have h0g := hg 0 (Nat.zero_lt_succ n)
    have h0gB : g 0 < B := by
      exact Nat.lt_of_lt_of_le h0g (Nat.pow_le_pow_right (by decide) (by omega))
    have hh := ih (fun i => f (i+1)) (fun i => g (i+1))
      (fun i hi => hf (i+1) (Nat.succ_lt_succ hi))
      (fun i hi => hg (i+1) (Nat.succ_lt_succ hi))
    have hsmall : (pack (n+1) f >>> s) &&& g 0 =
        (f 0 >>> s) &&& g 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [Nat.testBit_and, Nat.testBit_shiftRight]
      by_cases hj : s+j < 64
      · change ((f 0 + 2^64*pack n (fun i => f (i+1))).testBit (s+j) && (g 0).testBit j) = _
        rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ h0f, if_pos hj]
      · have hb : (g 0).testBit j = false := by
          apply Nat.testBit_lt_two_pow
          exact Nat.lt_of_lt_of_le h0g (Nat.pow_le_pow_right (by decide) (by omega))
        rw [hb]
        simp
    have hm : ((pack (n+1) f >>> s) &&& pack (n+1) g) % B =
        (f 0 >>> s) &&& g 0 := by
      change ((pack (n+1) f >>> s) &&& pack (n+1) g) % 2^64 = _
      rw [Nat.and_mod_two_pow]
      change (pack (n+1) f >>> s) % B &&& pack (n+1) g % B = _
      rw [pack_low n g h0gB]
      change ((pack (n+1) f >>> s) % 2^64) &&& g 0 = _
      rw [and_mod_left _ _ 64 h0gB, hsmall]
    have hd0 : (pack (n+1) f >>> s) / B =
        pack n (fun i => f (i+1)) >>> s := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, Nat.mul_comm (2^s) B, ← Nat.div_div_eq_div_mul,
        pack_high n f h0f]
    have hd : ((pack (n+1) f >>> s) &&& pack (n+1) g) / B =
        pack n (fun i => (f (i+1) >>> s) &&& g (i+1)) := by
      change ((pack (n+1) f >>> s) &&& pack (n+1) g) / 2^64 = _
      rw [Nat.and_div_two_pow]
      change ((pack (n+1) f >>> s) / B) &&& (pack (n+1) g / B) = _
      rw [hd0, pack_high n g h0gB, hh]
    have he := Nat.mod_add_div ((pack (n+1) f >>> s) &&& pack (n+1) g) B
    rw [hm, hd] at he
    exact he.symm


def div10 (l x : Nat) := ((x*3435973837) >>> 35) &&& (l*536870911)
def ge (l x c : Nat) := ((((l <<< 63)+x)-c*l) &&& (l <<< 63)) >>> 63
def select (m x : Nat) := (m*4294967295) &&& x

theorem scalar_div10 (x : Nat) (hx : x < 4294967296) :
    ((3435973837*x) >>> 35) &&& 536870911 = x/10 := by
  rw [Nat.shiftRight_eq_div_pow]
  have he : 3435973837*x / 34359738368 = x/10 := by omega
  change (3435973837*x / 34359738368) &&& 536870911 = _
  rw [he]
  exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 29) (by omega)

theorem div10_correct (n : Nat) (f : Nat → Nat)
    (hf : ∀ i < n, f i < 4294967296) :
    div10 (mask n) (pack n f) = pack n (fun i => f i/10) := by
  unfold div10
  rw [Nat.mul_comm (pack n f), pack_mul, mask_mul]
  rw [pack_shiftAnd n 35 (fun i => 3435973837*f i) (fun _ => 536870911)
    (by decide) (fun i hi => by
      have h := hf i hi
      change 3435973837*f i < 18446744073709551616
      omega) (fun _ _ => by decide)]
  exact pack_congr n _ _ (fun i hi => scalar_div10 _ (hf i hi))

theorem ge_correct (n c : Nat) (f : Nat → Nat)
    (hf : ∀ i < n, f i < 9223372036854775808)
    (hc : c ≤ 9223372036854775808) :
    ge (mask n) (pack n f) c = pack n (fun i => if c ≤ f i then 1 else 0) := by
  unfold ge
  rw [Nat.shiftRight_and_distrib, Nat.shiftLeft_shiftRight, Nat.shiftLeft_eq, mask_mul,
    pack_add, mask_eq_pack, pack_mul]
  rw [pack_sub n _ _ (fun i hi => by
    change c*1 ≤ 2^63+f i
    simp only [Nat.mul_one]
    change c ≤ 9223372036854775808+f i
    omega)]
  rw [pack_shiftAnd n 63 (fun i => 2^63 + f i - c*1) (fun _ => 1)
    (by decide) (fun i hi => by
      have h := hf i hi
      change 9223372036854775808+f i-c*1 < 18446744073709551616
      omega) (fun _ _ => by decide)]
  apply pack_congr
  intro i hi
  have h := hf i hi
  simp only [Nat.mul_one, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
  change ((9223372036854775808 + f i - c) / 9223372036854775808) % 2 = _
  by_cases hcf : c ≤ f i <;> simp only [hcf, if_true, if_false] <;> omega

theorem select_correct (n : Nat) (m f : Nat → Nat)
    (hm : ∀ i < n, m i ≤ 1) (hf : ∀ i < n, f i < 4294967296) :
    select (pack n m) (pack n f) = pack n (fun i => m i * f i) := by
  unfold select
  rw [Nat.mul_comm (pack n m), pack_mul]
  rw [pack_and n (fun i => 4294967295*m i) f
    (fun i hi => by
      have h := hm i hi
      change 4294967295*m i < 18446744073709551616
      omega)
    (fun i hi => Nat.lt_trans (hf i hi) (by decide))]
  apply pack_congr
  intro i hi
  have h := hm i hi
  have h0 : m i = 0 ∨ m i = 1 := by omega
  rcases h0 with h0 | h1
  · simp [h0]
  · simp only [h1, Nat.mul_one, Nat.one_mul]
    rw [Nat.and_comm]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 32) (hf i hi)

theorem bitMask_correct (n s : Nat) (f : Nat → Nat)
    (hs : s < 64) (hf : ∀ i < n, f i < B) :
    (pack n f >>> s) &&& mask n = pack n (fun i => (f i / 2^s)%2) := by
  rw [mask_eq_pack, pack_shiftAnd n s f (fun _ => 1) (by omega) hf
    (fun _ _ => by
      have h : 1 ≤ 64-s := by omega
      exact Nat.lt_of_lt_of_le (by decide : 1 < 2^1) (Nat.pow_le_pow_right (by decide) h))]
  apply pack_congr
  intro i hi
  simp [Nat.shiftRight_eq_div_pow]


def mulDigit (l a r : Nat) :=
  select (a &&& l) r + 2*select ((a >>> 1) &&& l) r +
  4*select ((a >>> 2) &&& l) r + 8*select ((a >>> 3) &&& l) r

theorem mulDigit_correct (n : Nat) (a r : Nat → Nat)
    (ha : ∀ i < n, a i < 10) (hr : ∀ i < n, r i < 4294967296) :
    mulDigit (mask n) (pack n a) (pack n r) = pack n (fun i => a i * r i) := by
  have haB : ∀ i < n, a i < B := fun i hi => Nat.lt_trans (ha i hi) (by decide)
  have h0 : pack n a &&& mask n = pack n (fun i => a i % 2) := by
    simpa using bitMask_correct n 0 a (by decide) haB
  unfold mulDigit
  rw [h0, bitMask_correct n 1 a (by decide) haB,
    bitMask_correct n 2 a (by decide) haB, bitMask_correct n 3 a (by decide) haB]
  rw [select_correct n _ r (fun i hi => by omega) hr,
    select_correct n _ r (fun i hi => by omega) hr,
    select_correct n _ r (fun i hi => by omega) hr,
    select_correct n _ r (fun i hi => by omega) hr]
  simp only [pack_mul, pack_add]
  apply pack_congr
  intro i hi
  have h : a i % 2 + 2*(a i / 2 % 2) + 4*(a i / 4 % 2) + 8*(a i / 8 % 2) = a i := by
    have := ha i hi
    omega
  change a i % 2 * r i + 2*(a i / 2 % 2 * r i) +
    4*(a i / 4 % 2 * r i) + 8*(a i / 8 % 2 * r i) = _
  calc
    _ = (a i % 2 + 2*(a i / 2 % 2) + 4*(a i / 4 % 2) + 8*(a i / 8 % 2))*r i := by
      simp only [Nat.add_mul, Nat.mul_assoc]
    _ = _ := by rw [h]


def powLoop (l a b : Nat) : Nat → Nat
 | 0 => l
 | k+1 =>
   let r := powLoop l a b k
   let m := ge l b (k+1)
   select m (mulDigit l a r) + select (l-m) r

theorem digit_pow_bound (a k : Nat) (ha : a < 10) (hk : k ≤ 9) :
    a^k ≤ 387420489 := by
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega : a ≤ 9) k)
    (Nat.pow_le_pow_right (by decide : 0 < 9) hk)

theorem powLoop_correct (n k : Nat) (a b : Nat → Nat)
    (ha : ∀ i < n, a i < 10) (hb : ∀ i < n, b i < 10) (hk : k ≤ 9) :
    powLoop (mask n) (pack n a) (pack n b) k =
      pack n (fun i => a i ^ min k (b i)) := by
  induction k with
  | zero => simp [powLoop, mask_eq_pack]
  | succ k ih =>
    have hr : ∀ i < n, a i ^ min k (b i) < 4294967296 := by
      intro i hi
      have := digit_pow_bound (a i) (min k (b i)) (ha i hi) (by omega)
      omega
    have hm : ∀ i < n, (if k+1 ≤ b i then 1 else 0 : Nat) ≤ 1 := by
      intro i hi
      split <;> omega
    have hmul : ∀ i < n, a i * a i ^ min k (b i) < 4294967296 := by
      intro i hi
      have hh := digit_pow_bound (a i) (min k (b i)) (ha i hi) (by omega)
      have h := Nat.mul_le_mul (show a i ≤ 9 by have := ha i hi; omega) hh
      omega
    simp only [powLoop]
    rw [ih (by omega), ge_correct n (k+1) b
      (fun i hi => by have := hb i hi; omega) (by omega),
      mulDigit_correct n a _ ha hr, select_correct n _ _ hm hmul]
    rw [mask_eq_pack, pack_sub n _ _ hm]
    rw [select_correct n _ _ (fun i hi => by omega) hr, pack_add]
    apply pack_congr
    intro i hi
    by_cases h : k+1 ≤ b i
    · simp [h, Nat.min_eq_left (show k ≤ b i by omega), Nat.pow_succ, Nat.mul_comm]
    · simp [h, Nat.min_eq_right (show b i ≤ k by omega),
        Nat.min_eq_right (show b i ≤ k+1 by omega)]

def lookup (l x : Nat) :=
  let a := div10 l x
  powLoop l a (x-10*a) 9

theorem lookup_correct (n : Nat) (x : Nat → Nat) (hx : ∀ i < n, x i < 100) :
    lookup (mask n) (pack n x) = pack n (fun i => (x i / 10)^(x i % 10)) := by
  simp only [lookup]
  rw [div10_correct n x (fun i hi => by have := hx i hi; omega), pack_mul,
    pack_sub n _ _ (fun i hi => by omega)]
  have he : pack n (fun i => x i - 10*(x i/10)) = pack n (fun i => x i%10) :=
    pack_congr n _ _ (fun i hi => by omega)
  rw [he, powLoop_correct n 9 _ _ (fun i hi => by have := hx i hi; omega)
    (fun i hi => by omega) (by decide)]
  apply pack_congr
  intro i hi
  rw [Nat.min_eq_right (by omega : x i % 10 ≤ 9)]


def scalarPairs : Nat → Nat → Nat
 | 0, _ => 0
 | k+1, x => (if 1 ≤ x then 1 else 0) * ((x%100/10)^(x%10)) +
    scalarPairs k (x/100)

def pairs (l : Nat) : Nat → Nat → Nat
 | 0, _ => 0
 | k+1, x =>
   let q := div10 l (div10 l x)
   select (ge l x 1) (lookup l (x-100*q)) + pairs l k q

set_option maxRecDepth 20000 in
theorem scalarPairs_bound (k x : Nat) :
    scalarPairs k x ≤ k*387420489 := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h := digit_pow_bound (x%100/10) (x%10) (by omega) (by omega)
    have h2 := ih (x/100)
    simp only [scalarPairs, Nat.succ_mul]
    split
    · simp only [Nat.one_mul]
      rw [Nat.add_comm (k * 387420489)]
      exact Nat.add_le_add h h2
    · simp only [Nat.zero_mul, Nat.zero_add]
      exact Nat.le_trans h2 (Nat.le_add_right _ _)

theorem pairs_correct (n k : Nat) (x : Nat → Nat) (hx : ∀ i < n, x i < 4294967296) :
    pairs (mask n) k (pack n x) = pack n (fun i => scalarPairs k (x i)) := by
  induction k generalizing x with
  | zero => simp [pairs, scalarPairs, pack_zero]
  | succ k ih =>
    simp only [pairs]
    rw [div10_correct n x hx, div10_correct n _ (fun i hi => by have := hx i hi; omega)]
    have hq : pack n (fun i => x i/10/10) = pack n (fun i => x i/100) :=
      pack_congr n _ _ (fun i hi => by omega)
    rw [hq, pack_mul, pack_sub n _ _ (fun i hi => by omega)]
    have hm : pack n (fun i => x i - 100*(x i/100)) = pack n (fun i => x i%100) :=
      pack_congr n _ _ (fun i hi => by omega)
    rw [hm, lookup_correct n _ (fun i hi => by omega),
      ge_correct n 1 x (fun i hi => by have := hx i hi; omega) (by decide),
      select_correct n _ _ (fun i hi => by split <;> omega)
        (fun i hi => by
          have := digit_pow_bound (x i%100/10) (x i%100%10) (by omega) (by omega)
          omega),
      ih _ (fun i hi => by have := hx i hi; omega), pack_add]
    apply pack_congr
    intro i hi
    have hh : x i%100%10 = x i%10 := by omega
    simp [scalarPairs, hh]


def ind (c x : Nat) : Nat := if c ≤ x then 1 else 0

def oddScalar (x : Nat) :=
  (1-ind 10 x)+(ind 100 x-ind 1000 x)+(ind 10000 x-ind 100000 x)+
  (ind 1000000 x-ind 10000000 x)+(ind 100000000 x-ind 1000000000 x)

def odd (l x : Nat) :=
  (l-ge l x 10)+(ge l x 100-ge l x 1000)+(ge l x 10000-ge l x 100000)+
  (ge l x 1000000-ge l x 10000000)+(ge l x 100000000-ge l x 1000000000)

theorem ind_le_one (c x : Nat) : ind c x ≤ 1 := by unfold ind; split <;> omega
theorem ind_antitone (c d x : Nat) (h : c ≤ d) : ind d x ≤ ind c x := by
  unfold ind
  split <;> split <;> omega

theorem oddScalar_le_one (x : Nat) : oddScalar x ≤ 1 := by
  unfold oddScalar ind
  split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> split <;> omega

theorem odd_correct (n : Nat) (x : Nat → Nat) (hx : ∀ i < n, x i < 4294967296) :
    odd (mask n) (pack n x) = pack n (fun i => oddScalar (x i)) := by
  have hh : ∀ c ≤ 1000000000, ge (mask n) (pack n x) c = pack n (fun i => ind c (x i)) :=
    fun c hc => ge_correct n c x (fun i hi => by have := hx i hi; omega) (by omega)
  unfold odd
  rw [hh 10 (by decide), hh 100 (by decide), hh 1000 (by decide),
    hh 10000 (by decide), hh 100000 (by decide), hh 1000000 (by decide),
    hh 10000000 (by decide), hh 100000000 (by decide), hh 1000000000 (by decide)]
  rw [mask_eq_pack, pack_sub n _ _ (fun i hi => ind_le_one _ _),
    pack_sub n _ _ (fun i hi => ind_antitone _ _ _ (by decide)),
    pack_sub n _ _ (fun i hi => ind_antitone _ _ _ (by decide)),
    pack_sub n _ _ (fun i hi => ind_antitone _ _ _ (by decide)),
    pack_sub n _ _ (fun i hi => ind_antitone _ _ _ (by decide))]
  simp only [pack_add, oddScalar]

def scalarStep (x : Nat) :=
  let o := oddScalar x
  o*(x%10) + scalarPairs 5 (o*(x/10)+(1-o)*x)

def step (l x : Nat) :=
  let q := div10 l x
  let o := odd l x
  select o (x-10*q) + pairs l 5 (select o q + select (l-o) x)

theorem scalarStep_bound (x : Nat) : scalarStep x < 4294967296 := by
  have h := oddScalar_le_one x
  have h2 := scalarPairs_bound 5 (oddScalar x*(x/10)+(1-oddScalar x)*x)
  have h3 := Nat.mul_le_mul h (show x%10 ≤ 9 by omega)
  simp only [scalarStep]
  omega

theorem step_correct (n : Nat) (x : Nat → Nat) (hx : ∀ i < n, x i < 4294967296) :
    step (mask n) (pack n x) = pack n (fun i => scalarStep (x i)) := by
  simp only [step]
  rw [div10_correct n x hx, odd_correct n x hx, pack_mul,
    pack_sub n _ _ (fun i hi => by omega)]
  have he : pack n (fun i => x i - 10*(x i/10)) = pack n (fun i => x i%10) :=
    pack_congr n _ _ (fun i hi => by omega)
  rw [he, select_correct n _ _ (fun i hi => oddScalar_le_one _) (fun i hi => by omega),
    select_correct n _ _ (fun i hi => oddScalar_le_one _) (fun i hi => by have := hx i hi; omega),
    mask_eq_pack, pack_sub n _ _ (fun i hi => oddScalar_le_one _),
    select_correct n _ _ (fun i hi => by omega) hx, pack_add]
  rw [← mask_eq_pack]
  rw [pairs_correct n 5 _ (fun i hi => by
    have hh := hx i hi
    have h := oddScalar_le_one (x i)
    have h0 : oddScalar (x i) = 0 ∨ oddScalar (x i) = 1 := by omega
    rcases h0 with h0 | h1
    · simp [h0, hh]
    · simp [h1]; omega)]
  rw [pack_add]
  rfl





set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
def pw : List ℕ → ℕ
  | a :: b :: t => a ^ b + pw t
  | [a] => a
  | [] => 0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
def f (n : ℕ) : ℕ := pw (Nat.digits 10 n).reverse

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem digit_pow_le (a b : ℕ) (ha : a < 10) (hb : b < 10) : a^b ≤ 387420489 := by
  calc
    a^b ≤ 9^b := Nat.pow_le_pow_left (by omega) _
    _ ≤ 9^9 := Nat.pow_le_pow_right (by decide) (by omega)
    _ = _ := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem pw_bound (l : List ℕ) (h : ∀ a ∈ l, a < 10) : pw l ≤ l.length * 387420489 := by
  match l with
  | [] => simp [pw]
  | [a] => have ha := h a (by simp); simp [pw]; omega
  | a :: b :: t =>
    have hp := digit_pow_le a b (h a (by simp)) (h b (by simp))
    have ht := pw_bound t (fun d hd => h d (by simp [hd]))
    simp only [pw, List.length_cons]
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem exponential_bound (k : ℕ) : (k + 11) * 387420489 < 10^(k+10) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k.succ + 10 = (k+10)+1 by omega, pow_succ]
    calc
      (k.succ+11)*387420489 ≤ (2*(k+11))*387420489 := Nat.mul_le_mul_right _ (by omega)
      _ = ((k+11)*387420489)*2 := by ac_rfl
      _ < 10^(k+10)*2 := Nat.mul_lt_mul_of_pos_right ih (by decide)
      _ ≤ 10^(k+10)*10 := Nat.mul_le_mul_left _ (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem f_lt_large (n : ℕ) (hn : 10^10 ≤ n) : f n < n := by
  let l := (Nat.digits 10 n).length
  have hl : 10 < l := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).2 hn
  have hb : f n ≤ l * 387420489 := by
    unfold f
    have h := pw_bound (Nat.digits 10 n).reverse (fun d hd => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd))
    rw [List.length_reverse] at h
    exact h
  have hpow : 10^(l-1) ≤ n := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).1 (by omega : l-1 < l)
  have he := exponential_bound (l-11)
  rw [show l-11+11 = l by omega, show l-11+10 = l-1 by omega] at he
  exact lt_of_le_of_lt hb (lt_of_lt_of_le he hpow)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem reduce_to_finite (h : ∀ n : ℕ, n < 10^10 → ∃ k : ℕ, f^[k] n < 10) :
    ∀ n : ℕ, ∃ k : ℕ, f^[k] n < 10 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < 10^10
    · exact h n hn
    · obtain ⟨k, hk⟩ := ih (f n) (f_lt_large n (by omega))
      exact ⟨k+1, by simpa [Function.iterate_succ_apply] using hk⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem pw_append_one (l : List ℕ) (a : ℕ) (h : l.length % 2 = 0) :
    pw (l ++ [a]) = pw l + a := by
  match l with
  | [] => simp [pw]
  | [b] => simp at h
  | b :: c :: t =>
    have ht : t.length % 2 = 0 := by simp at h; omega
    simp only [List.cons_append, pw]
    rw [pw_append_one t a ht]
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem pw_append_pair (l : List ℕ) (a b : ℕ) (h : l.length % 2 = 0) :
    pw (l ++ [a,b]) = pw l + a^b := by
  match l with
  | [] => simp [pw]
  | [c] => simp at h
  | c :: d :: t =>
    have ht : t.length % 2 = 0 := by simp at h; omega
    simp only [List.cons_append, pw]
    rw [pw_append_pair t a b ht]
    omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem digits_div (n : ℕ) (hn : 0 < n) :
    Nat.digits 10 n = n % 10 :: Nat.digits 10 (n / 10) :=
  Nat.digits_eq_cons_digits_div (by decide) (by omega)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem scalarPairs_eq (k n : ℕ) (hlen : (Nat.digits 10 n).length ≤ 2*k)
    (heven : (Nat.digits 10 n).length % 2 = 0) : scalarPairs k n = f n := by
  induction k generalizing n with
  | zero =>
    have hn : n < 10^0 := (Nat.digits_length_le_iff (by decide : 1 < 10) n).1 (by omega)
    have : n = 0 := by omega
    subst n
    simp [scalarPairs, f, pw]
  | succ k ih =>
    by_cases hn : n = 0
    · subst n
      simp [scalarPairs, f, pw, ih 0 (by simp) (by simp)]
    · have hten : 10 ≤ n := by
        by_contra! h
        rw [Nat.digits_of_lt 10 n hn h] at heven
        simp at heven
      have hd := digits_div n (by omega)
      have hd' := digits_div (n/10) (by omega)
      rw [hd'] at hd
      have he : n/10/10 = n/100 := by omega
      rw [he] at hd
      have htlen : (Nat.digits 10 (n/100)).length ≤ 2*k := by rw [hd] at hlen; simp at hlen; omega
      have hteven : (Nat.digits 10 (n/100)).length % 2 = 0 := by rw [hd] at heven; simp at heven; omega
      unfold f
      rw [hd, List.reverse_cons, List.reverse_cons, List.append_assoc]
      change scalarPairs (k+1) n = pw ((Nat.digits 10 (n/100)).reverse ++ [n/10%10,n%10])
      rw [pw_append_pair _ _ _ (by simpa using hteven)]
      simp only [scalarPairs, if_pos (show 1 ≤ n by omega), Nat.one_mul]
      rw [ih _ htlen hteven]
      unfold f
      rw [show n%100/10 = n/10%10 by omega]
      omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem oddScalar_eq (n : ℕ) (hn : n < 10^10) (hn0 : n ≠ 0) :
    oddScalar n = (Nat.digits 10 n).length % 2 := by
  have hlen : (Nat.digits 10 n).length ≤ 10 := (Nat.digits_length_le_iff (by decide : 1 < 10) n).2 hn
  have hpos : 0 < (Nat.digits 10 n).length := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hn0)
  let d := (Nat.digits 10 n).length
  change oddScalar n = d % 2
  change d ≤ 10 at hlen
  change 0 < d at hpos
  have hlo : 10^(d-1) ≤ n := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).1 (by omega : d-1 < d)
  have hhi : n < 10^d := (Nat.digits_length_le_iff (by decide : 1 < 10) n).1 (by rfl : d ≤ d)
  interval_cases d <;> norm_num at hlo hhi ⊢
  · simp only [oddScalar, ind, if_neg (by omega : ¬ 10 ≤ n), if_neg (by omega : ¬ 100 ≤ n), if_neg (by omega : ¬ 1000 ≤ n), if_neg (by omega : ¬ 10000 ≤ n), if_neg (by omega : ¬ 100000 ≤ n), if_neg (by omega : ¬ 1000000 ≤ n), if_neg (by omega : ¬ 10000000 ≤ n), if_neg (by omega : ¬ 100000000 ≤ n), if_neg (by omega : ¬ 1000000000 ≤ n)]
  · simp only [oddScalar, ind, if_pos (by omega : 10 ≤ n), if_neg (by omega : ¬ 100 ≤ n), if_neg (by omega : ¬ 1000 ≤ n), if_neg (by omega : ¬ 10000 ≤ n), if_neg (by omega : ¬ 100000 ≤ n), if_neg (by omega : ¬ 1000000 ≤ n), if_neg (by omega : ¬ 10000000 ≤ n), if_neg (by omega : ¬ 100000000 ≤ n), if_neg (by omega : ¬ 1000000000 ≤ n)]
  · simp only [oddScalar, ind, if_pos (by omega : 10 ≤ n), if_pos (by omega : 100 ≤ n), if_neg (by omega : ¬ 1000 ≤ n), if_neg (by omega : ¬ 10000 ≤ n), if_neg (by omega : ¬ 100000 ≤ n), if_neg (by omega : ¬ 1000000 ≤ n), if_neg (by omega : ¬ 10000000 ≤ n), if_neg (by omega : ¬ 100000000 ≤ n), if_neg (by omega : ¬ 1000000000 ≤ n)]
  · simp only [oddScalar, ind, if_pos (by omega : 10 ≤ n), if_pos (by omega : 100 ≤ n), if_pos (by omega : 1000 ≤ n), if_neg (by omega : ¬ 10000 ≤ n), if_neg (by omega : ¬ 100000 ≤ n), if_neg (by omega : ¬ 1000000 ≤ n), if_neg (by omega : ¬ 10000000 ≤ n), if_neg (by omega : ¬ 100000000 ≤ n), if_neg (by omega : ¬ 1000000000 ≤ n)]
  · simp only [oddScalar, ind, if_pos (by omega : 10 ≤ n), if_pos (by omega : 100 ≤ n), if_pos (by omega : 1000 ≤ n), if_pos (by omega : 10000 ≤ n), if_neg (by omega : ¬ 100000 ≤ n), if_neg (by omega : ¬ 1000000 ≤ n), if_neg (by omega : ¬ 10000000 ≤ n), if_neg (by omega : ¬ 100000000 ≤ n), if_neg (by omega : ¬ 1000000000 ≤ n)]
  · simp only [oddScalar, ind, if_pos (by omega : 10 ≤ n), if_pos (by omega : 100 ≤ n), if_pos (by omega : 1000 ≤ n), if_pos (by omega : 10000 ≤ n), if_pos (by omega : 100000 ≤ n), if_neg (by omega : ¬ 1000000 ≤ n), if_neg (by omega : ¬ 10000000 ≤ n), if_neg (by omega : ¬ 100000000 ≤ n), if_neg (by omega : ¬ 1000000000 ≤ n)]
  · simp only [oddScalar, ind, if_pos (by omega : 10 ≤ n), if_pos (by omega : 100 ≤ n), if_pos (by omega : 1000 ≤ n), if_pos (by omega : 10000 ≤ n), if_pos (by omega : 100000 ≤ n), if_pos (by omega : 1000000 ≤ n), if_neg (by omega : ¬ 10000000 ≤ n), if_neg (by omega : ¬ 100000000 ≤ n), if_neg (by omega : ¬ 1000000000 ≤ n)]
  · simp only [oddScalar, ind, if_pos (by omega : 10 ≤ n), if_pos (by omega : 100 ≤ n), if_pos (by omega : 1000 ≤ n), if_pos (by omega : 10000 ≤ n), if_pos (by omega : 100000 ≤ n), if_pos (by omega : 1000000 ≤ n), if_pos (by omega : 10000000 ≤ n), if_neg (by omega : ¬ 100000000 ≤ n), if_neg (by omega : ¬ 1000000000 ≤ n)]
  · simp only [oddScalar, ind, if_pos (by omega : 10 ≤ n), if_pos (by omega : 100 ≤ n), if_pos (by omega : 1000 ≤ n), if_pos (by omega : 10000 ≤ n), if_pos (by omega : 100000 ≤ n), if_pos (by omega : 1000000 ≤ n), if_pos (by omega : 10000000 ≤ n), if_pos (by omega : 100000000 ≤ n), if_neg (by omega : ¬ 1000000000 ≤ n)]
  · simp only [oddScalar, ind, if_pos (by omega : 10 ≤ n), if_pos (by omega : 100 ≤ n), if_pos (by omega : 1000 ≤ n), if_pos (by omega : 10000 ≤ n), if_pos (by omega : 100000 ≤ n), if_pos (by omega : 1000000 ≤ n), if_pos (by omega : 10000000 ≤ n), if_pos (by omega : 100000000 ≤ n), if_pos (by omega : 1000000000 ≤ n)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem scalarStep_eq (n : ℕ) (hn : n < 10^10) : scalarStep n = f n := by
  by_cases hn0 : n = 0
  · subst n; decide
  · have ho := oddScalar_eq n hn hn0
    have hl : (Nat.digits 10 n).length ≤ 10 := (Nat.digits_length_le_iff (by decide : 1 < 10) n).2 hn
    have hm : (Nat.digits 10 n).length % 2 = 0 ∨ (Nat.digits 10 n).length % 2 = 1 := by omega
    rcases hm with he | ho'
    · unfold scalarStep
      rw [ho, he]
      simp only [Nat.zero_mul, Nat.sub_zero, Nat.one_mul, Nat.zero_add]
      exact scalarPairs_eq 5 n (by omega) he
    · unfold scalarStep
      rw [ho, ho']
      simp only [Nat.one_mul, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      have hd := digits_div n (by omega)
      have hlen : (Nat.digits 10 (n/10)).length ≤ 2*5 := by rw [hd] at hl; simp at hl; omega
      have hpar : (Nat.digits 10 (n/10)).length % 2 = 0 := by rw [hd] at ho'; simp at ho'; omega
      rw [scalarPairs_eq 5 _ hlen hpar]
      unfold f
      rw [hd, List.reverse_cons, pw_append_one _ _ (by simpa using hpar)]
      omega




end PackedPowertrain

namespace PackedPowertrain
-- Stop updating a lane as soon as it reaches the next tier.
set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
def scalarStop (t x : ℕ) := if t ≤ x then scalarStep x else x

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
def stopStep (t l x : ℕ) :=
  let m := ge l x t
  select m (step l x) + select (l-m) x

-- Generic iterator, so the kernel checks composition before substituting the bit-parallel operation.
set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
def runIter (g : ℕ → ℕ) : ℕ → ℕ → ℕ
 | 0, x => x
 | k+1, x => runIter g k (g x)

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
def stopSteps (t l k x : ℕ) := runIter (stopStep t l) k x

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
theorem scalarStop_bound (t x : ℕ) (hx : x < 4294967296) : scalarStop t x < 4294967296 := by
  unfold scalarStop; split
  · exact scalarStep_bound _
  · exact hx

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
theorem stopStep_correct (t n : ℕ) (f : ℕ → ℕ) (ht : t ≤ 9223372036854775808)
    (hf : ∀ i < n, f i < 4294967296) :
    stopStep t (mask n) (pack n f) = pack n (fun i => scalarStop t (f i)) := by
  simp only [stopStep]
  rw [ge_correct n t f (fun i hi => by have := hf i hi; omega) ht,
    step_correct n f hf]
  have hm : ∀ i < n, (if t ≤ f i then 1 else 0 : ℕ) ≤ 1 := by
    intro i hi; split <;> omega
  rw [select_correct n (fun i => if t ≤ f i then 1 else 0) (fun i => scalarStep (f i)) hm (fun i hi => scalarStep_bound _), mask_eq_pack,
    pack_sub n _ _ hm, select_correct n _ _ (fun i hi => by omega) hf, pack_add]
  apply pack_congr
  intro i hi
  unfold scalarStop
  by_cases h : t ≤ f i <;> simp [h]

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
def scalarIter (t k x : ℕ) := runIter (scalarStop t) k x

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
theorem runIter_bound (g : ℕ → ℕ) (M k x : ℕ) (hg : ∀ y < M, g y < M) (hx : x < M) :
    runIter g k x < M := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (g x) (hg x hx)

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
theorem stop_iter_bound (t k x : ℕ) (hx : x < 4294967296) :
    scalarIter t k x < 4294967296 :=
  runIter_bound (scalarStop t) 4294967296 k x (scalarStop_bound t) hx

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
theorem runIter_lift (P : (ℕ → ℕ) → ℕ) (F G : ℕ → ℕ) (Q : (ℕ → ℕ) → Prop)
    (hstep : ∀ g, Q g → F (P g) = P (fun i => G (g i)))
    (hbound : ∀ g, Q g → Q (fun i => G (g i))) (k : ℕ) (g : ℕ → ℕ) (hg : Q g) :
    runIter F k (P g) = P (fun i => runIter G k (g i)) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    change runIter F k (F (P g)) = P (fun i => runIter G k (G (g i)))
    rw [hstep g hg]
    exact ih (fun i => G (g i)) (hbound g hg)

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
theorem stopSteps_correct (t n k : ℕ) (g : ℕ → ℕ) (ht : t ≤ 9223372036854775808)
    (hg : ∀ i < n, g i < 4294967296) :
    stopSteps t (mask n) k (pack n g) = pack n (fun i => scalarIter t k (g i)) :=
  runIter_lift (pack n) (stopStep t (mask n)) (scalarStop t)
    (fun g => ∀ i < n, g i < 4294967296)
    (fun g h => stopStep_correct t n g ht h)
    (fun g h i hi => scalarStop_bound t (g i) (h i hi)) k g hg

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
theorem stop_sound (t k x : ℕ) (hx : x < 4294967296)
    (h : scalarIter t k x < t) : ∃ j : ℕ, f^[j] x < t := by
  induction k generalizing x with
  | zero => exact ⟨0,h⟩
  | succ k ih =>
    by_cases hxt : x < t
    · exact ⟨0,hxt⟩
    · change scalarIter t k (scalarStop t x) < t at h
      have hs : scalarStop t x = f x := by
        unfold scalarStop
        rw [if_pos (by omega : t ≤ x), scalarStep_eq _ (by omega)]
      obtain ⟨j,hj⟩ := ih _ (scalarStop_bound _ _ hx) h
      rw [hs] at hj
      exact ⟨j+1, by simpa [Function.iterate_succ_apply] using hj⟩

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
theorem check_packed_sound (t n k : ℕ) (g : ℕ → ℕ) (ht : t ≤ 9223372036854775808)
    (hg : ∀ i < n, g i < 4294967296)
    (h : ge (mask n) (stopSteps t (mask n) k (pack n g)) t = 0) :
    ∀ i < n, ∃ j : ℕ, f^[j] (g i) < t := by
  rw [stopSteps_correct t n k g ht hg,
    ge_correct n t _ (fun i hi => by have := stop_iter_bound t k _ (hg i hi); omega) ht] at h
  intro i hi
  have he := pack_extract n (fun i => if t ≤ scalarIter t k (g i) then 1 else 0)
    (fun i hi => by split <;> decide) i hi
  rw [h] at he
  have hlt : scalarIter t k (g i) < t := by
    by_contra! hbad
    simp [hbad] at he
  exact stop_sound t k _ (hg i hi) hlt


end PackedPowertrain

namespace PackedPowertrain
-- A list specification for packed concatenation and offsets.
set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
def encode : List ℕ → ℕ
 | [] => 0
 | x::xs => x + B*encode xs

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
theorem encode_eq_pack (l : List ℕ) : encode l = pack l.length (fun i => l[i]?.getD 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [encode, List.length_cons, pack, List.getElem?_cons_zero, Option.getD_some, ih]
    congr 1

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
theorem encode_append (l r : List ℕ) : encode (l++r) = encode l + B^l.length * encode r := by
  induction l with
  | nil => simp [encode]
  | cons x xs ih => simp only [List.cons_append, encode, ih, List.length_cons, Nat.pow_succ, Nat.mul_add]; ring

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
theorem encode_map_add (l : List ℕ) (c : ℕ) :
    encode (l.map (fun x => c+x)) = encode l + c*mask l.length := by
  induction l with
  | nil => simp [encode,mask]
  | cons x xs ih =>
    have hm : mask (xs.length+1) = 1+B*mask xs.length := by
      rw [mask_eq_pack (xs.length+1), mask_eq_pack xs.length]
      rfl
    simp only [List.map_cons, encode, ih, List.length_cons, hm]
    ring

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
structure Packed where
  count : ℕ
  data : ℕ

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
def emptyP : Packed := ⟨0,0⟩
set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
def singleP (x : ℕ) : Packed := ⟨1,x⟩
set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
def joinP (p q : Packed) : Packed := ⟨p.count+q.count,p.data+(q.data <<< (64*p.count))⟩
set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
def offsetP (p : Packed) (c : ℕ) : Packed := ⟨p.count,p.data+c*mask p.count⟩
set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
def Represents (p : Packed) (l : List ℕ) : Prop := p.count = l.length ∧ p.data = encode l

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
theorem empty_rep : Represents emptyP [] := ⟨rfl,rfl⟩
set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
theorem single_rep (x : ℕ) : Represents (singleP x) [x] := by simp [Represents,singleP,encode]
set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
theorem join_rep {p q : Packed} {l r : List ℕ} (hp : Represents p l) (hq : Represents q r) :
    Represents (joinP p q) (l++r) := by
  rcases hp with ⟨hpc,hpd⟩; rcases hq with ⟨hqc,hqd⟩
  simp only [Represents,joinP,hpc,hpd,hqc,hqd,List.length_append,encode_append,true_and]
  rw [Nat.shiftLeft_eq, Nat.pow_mul]
  change encode l + encode r * B^l.length = _
  rw [Nat.mul_comm (encode r)]
set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
theorem offset_rep {p : Packed} {l : List ℕ} (hp : Represents p l) (c : ℕ) :
    Represents (offsetP p c) (l.map (fun x => c+x)) := by
  rcases hp with ⟨hpc,hpd⟩
  simp [Represents,offsetP,hpc,hpd,encode_map_add]

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
def checkP (t k : ℕ) (p : Packed) : Bool :=
  decide (ge (mask p.count) (stopSteps t (mask p.count) k p.data) t = 0)

set_option maxHeartbeats 150000 in
set_option maxRecDepth 2000 in
theorem checkP_sound {t k : ℕ} {p : Packed} {l : List ℕ} (hp : Represents p l)
    (ht : t ≤ 9223372036854775808) (hl : ∀ x ∈ l, x < 4294967296)
    (hc : checkP t k p = true) : ∀ x ∈ l, ∃ j : ℕ, f^[j] x < t := by
  rcases hp with ⟨hpc,hpd⟩
  unfold checkP at hc
  have h := of_decide_eq_true hc
  rw [hpc,hpd,encode_eq_pack] at h
  have hg : ∀ i < l.length, l[i]?.getD 0 < 4294967296 := by
    intro i hi
    rw [List.getElem?_eq_getElem hi,Option.getD_some]
    exact hl _ (List.getElem_mem hi)
  intro x hx
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hx
  have hres := check_packed_sound t l.length k (fun i => l[i]?.getD 0) ht hg h i hi
  rw [List.getElem?_eq_getElem hi,Option.getD_some,he] at hres
  exact hres

end PackedPowertrain

namespace PackedPowertrain

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
def weights : List ℕ := [387420489,134217728,43046721,40353607,16777216,10077696,5764801,4782969,2097152,1953125,1679616,823543,531441,390625,279936,262144,117649,78125,65536,59049,46656,32768,19683,16807,16384,15625,7776,6561,4096,3125,2401,2187,1296,1024,729,625,512,343,256,243,216,128,125,81,64,49,36,32,27,25,16,9,8,7,6,5,4,3,2,1,0]

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem digit_pow_mem_fin : ∀ a b : Fin 10, (a : ℕ) ^ (b : ℕ) ∈ weights := by decide

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem digit_pow_mem (a b : ℕ) (ha : a<10) (hb : b<10) : a^b ∈ weights :=
  digit_pow_mem_fin ⟨a,ha⟩ ⟨b,hb⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem zero_mem : 0 ∈ weights := by decide

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
def sums : ℕ → List ℕ → List ℕ
 | 0, _ => [0]
 | _+1, [] => []
 | k+1, w::ws => sums (k+1) ws ++ (sums k (w::ws)).map (fun x => w+x)
termination_by k ws => k + ws.length

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem sum_mem (k : ℕ) (ws l : List ℕ) (hlen : l.length=k) (hmem : ∀ a ∈ l, a ∈ ws) : l.sum ∈ sums k ws := by
  match k, ws with
  | 0, _ =>
    have he : l=[] := List.length_eq_zero_iff.mp hlen
    subst l
    simp [sums]
  | k+1, [] =>
    cases l with
    | nil => simp at hlen
    | cons a t => exact False.elim (by simpa using hmem a (by simp))
  | k+1, w::ws =>
    rw [sums]
    apply List.mem_append.mpr
    by_cases hw : w ∈ l
    · right
      have he := List.perm_cons_erase hw
      have hl : (l.erase w).length=k := by
        rw [List.length_erase_of_mem hw,hlen]; omega
      have hm : ∀ a ∈ l.erase w, a ∈ w::ws := fun a ha => hmem a (List.mem_of_mem_erase ha)
      have hr := sum_mem k (w::ws) (l.erase w) hl hm
      refine List.mem_map.mpr ⟨(l.erase w).sum,hr,?_⟩
      simpa using he.sum_eq.symm
    · left
      exact sum_mem (k+1) ws l hlen (fun a ha => by
        have hh := List.mem_cons.mp (hmem a ha)
        rcases hh with he | hm
        · subst a; exact False.elim (hw ha)
        · exact hm)
termination_by k + ws.length

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
def maxW : List ℕ → ℕ
 | [] => 0
 | w::ws => max w (maxW ws)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem maxW_mem (ws : List ℕ) (x : ℕ) (hx : x∈ws) : x≤ maxW ws := by
  induction ws with
  | nil => simp at hx
  | cons w ws ih =>
    rw [maxW]
    rcases List.mem_cons.mp hx with he | hm
    · subst x; exact le_max_left _ _
    · exact le_trans (ih hm) (le_max_right _ _)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem sums_bound (k : ℕ) (ws : List ℕ) (x : ℕ) (hx : x∈sums k ws) : x≤k*maxW ws := by
  match k, ws with
  | 0, _ => simpa [sums] using hx
  | k+1, [] => simp [sums] at hx
  | k+1, w::ws =>
    rw [sums] at hx
    rcases List.mem_append.mp hx with hm | hm
    · exact le_trans (sums_bound (k+1) ws x hm) (Nat.mul_le_mul_left _ (le_max_right _ _))
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
      have hb := sums_bound k (w::ws) y hy
      rw [Nat.add_mul, Nat.one_mul]
      have hw : w≤ maxW (w::ws) := le_max_left _ _
      omega
termination_by k + ws.length

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem pw_has_weights (l : List ℕ) (k : ℕ) (hl : l.length≤2*k) (hd : ∀ d ∈ l, d<10) :
    ∃ r : List ℕ, r.length=k ∧ (∀ a∈r,a∈weights) ∧ r.sum=pw l := by
  induction k generalizing l with
  | zero =>
    have he : l=[] := List.length_eq_zero_iff.mp (by omega)
    subst l
    exact ⟨[],rfl,by simp,rfl⟩
  | succ k ih =>
    match l with
    | [] =>
      obtain ⟨r,hr,hm,hs⟩ := ih [] (by simp) (by simp)
      exact ⟨0::r,by simp [hr],by simpa [List.mem_cons,zero_mem] using hm,by simp [hs,pw]⟩
    | [a] =>
      obtain ⟨r,hr,hm,hs⟩ := ih [] (by simp) (by simp)
      have ha : a∈weights := by simpa using digit_pow_mem a 1 (hd a (by simp)) (by decide)
      refine ⟨a::r,by simp [hr],?_,by simp [hs,pw]⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ha
      · exact hm b hb
    | a::b::t =>
      obtain ⟨r,hr,hm,hs⟩ := ih t (by simp at hl; omega) (fun d hd' => hd d (by simp [hd']))
      refine ⟨a^b::r,by simp [hr],?_,by simp [hs,pw]⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact digit_pow_mem a b (hd a (by simp)) (hd b (by simp))
      · exact hm c hc

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem f_mem_sums (k n : ℕ) (h : n<10^(2*k)) : f n∈sums k weights := by
  have hl : (Nat.digits 10 n).length≤2*k := (Nat.digits_length_le_iff (by decide : 1<10) n).2 h
  obtain ⟨r,hr,hm,hs⟩ := pw_has_weights (Nat.digits 10 n).reverse k (by simpa using hl)
    (fun d hd => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hd))
  unfold f
  rw [← hs]
  exact sum_mem k weights r hr hm

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
structure Rows where
  one : Packed
  two : Packed
  three : Packed

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
def packedRows : List ℕ → Rows
 | [] => ⟨emptyP,emptyP,emptyP⟩
 | w::ws =>
   let r := packedRows ws
   let p1 := joinP r.one (singleP w)
   let p2 := joinP r.two (offsetP p1 w)
   let p3 := joinP r.three (offsetP p2 w)
   ⟨p1,p2,p3⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem rows_rep (ws : List ℕ) :
    Represents (packedRows ws).one (sums 1 ws) ∧
    Represents (packedRows ws).two (sums 2 ws) ∧
    Represents (packedRows ws).three (sums 3 ws) := by
  induction ws with
  | nil => simp [packedRows,sums,empty_rep]
  | cons w ws ih =>
    rcases ih with ⟨h1,h2,h3⟩
    let r := packedRows ws
    let p1 := joinP r.one (singleP w)
    let p2 := joinP r.two (offsetP p1 w)
    let p3 := joinP r.three (offsetP p2 w)
    have h1' : Represents p1 (sums 1 (w::ws)) := by
      rw [sums]
      change Represents (joinP r.one (singleP w)) (sums 1 ws ++ (sums 0 (w::ws)).map (fun x=>w+x))
      have he : (sums 0 (w::ws)).map (fun x=>w+x) = [w] := by simp [sums]
      rw [he]
      exact join_rep h1 (single_rep w)
    have h2' : Represents p2 (sums 2 (w::ws)) := by
      rw [sums]
      exact join_rep h2 (offset_rep h1' w)
    have h3' : Represents p3 (sums 3 (w::ws)) := by
      rw [sums]
      exact join_rep h3 (offset_rep h2' w)
    exact ⟨h1',h2',h3'⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
def smallPack (k : ℕ) (ws : List ℕ) : Packed :=
  match k with
  | 0 => singleP 0
  | 1 => (packedRows ws).one
  | 2 => (packedRows ws).two
  | _ => (packedRows ws).three

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem smallPack_rep (k : ℕ) (ws : List ℕ) (hk : k≤3) : Represents (smallPack k ws) (sums k ws) := by
  interval_cases k
  · simpa [smallPack,sums] using single_rep 0
  · exact (rows_rep ws).1
  · exact (rows_rep ws).2.1
  · exact (rows_rep ws).2.2

end PackedPowertrain

namespace PackedPowertrain

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
structure Task where
  k : ℕ
  ws : List ℕ
  c : ℕ

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
def tasksAux (T : ℕ) : ℕ → ℕ → List ℕ → ℕ → List Task
 | 0, _, _, _ => []
 | fuel+1,k,ws,c =>
  if c+k*maxW ws<T then []
  else if k≤3 then [⟨k,ws,c⟩]
  else match k,ws with
  | k+1,w::ws => tasksAux T fuel (k+1) ws c ++ tasksAux T fuel k (w::ws) (c+w)
  | _,_ => []

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
def tasks (T k : ℕ) (ws : List ℕ) (c : ℕ) := tasksAux T (k+ws.length+1) k ws c

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
def Task.Good (T : ℕ) (a : Task) : Prop := ∀ x∈sums a.k a.ws, ∃ j : ℕ, f^[j] (a.c+x)<T

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem tasksAux_cover (T fuel k : ℕ) (ws : List ℕ) (c : ℕ) (hf : k+ws.length<fuel)
    (h : ∀ a∈tasksAux T fuel k ws c, a.Good T) : ∀ x∈sums k ws, ∃ j : ℕ, f^[j] (c+x)<T := by
  induction fuel generalizing k ws c with
  | zero => omega
  | succ fuel ih =>
    intro x hx
    change ∀ a ∈ (if c+k*maxW ws<T then [] else if k≤3 then [⟨k,ws,c⟩] else
      match k,ws with
      | k+1,w::ws => tasksAux T fuel (k+1) ws c ++ tasksAux T fuel k (w::ws) (c+w)
      | _,_ => []), a.Good T at h
    by_cases hp : c+k*maxW ws<T
    · exact ⟨0,by simp only [Function.iterate_zero,id_eq]; have hb := sums_bound k ws x hx; omega⟩
    rw [if_neg hp] at h
    by_cases hk : k≤3
    · rw [if_pos hk] at h
      exact h ⟨k,ws,c⟩ (by simp) x hx
    rw [if_neg hk] at h
    cases k with
    | zero => omega
    | succ k =>
      cases ws with
      | nil => simp [sums] at hx
      | cons w ws =>
        rw [sums] at hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ih (k+1) ws c (by simp at hf; omega) (fun a ha => h a (List.mem_append_left _ ha)) x hx
        · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
          obtain ⟨j,hj⟩ := ih k (w::ws) (c+w) (by simp at hf ⊢; omega)
            (fun a ha => h a (List.mem_append_right _ ha)) y hy
          exact ⟨j,by simpa only [Nat.add_assoc] using hj⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem tasks_cover (T k : ℕ) (ws : List ℕ) (c : ℕ)
    (h : ∀ a∈tasks T k ws c, a.Good T) : ∀ x∈sums k ws, ∃ j : ℕ, f^[j] (c+x)<T :=
  tasksAux_cover T (k+ws.length+1) k ws c (by omega) h

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
def checkTask (T steps : ℕ) (a : Task) : Bool :=
  decide (a.k≤3 ∧ a.c+a.k*maxW a.ws<4294967296 ∧ T≤9223372036854775808) &&
    checkP T steps (offsetP (smallPack a.k a.ws) a.c)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem checkTask_sound (T steps : ℕ) (a : Task) (h : checkTask T steps a = true) : a.Good T := by
  unfold checkTask at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hb,hc⟩ := h
  obtain ⟨hk,hm,ht⟩ := of_decide_eq_true hb
  have hr := offset_rep (smallPack_rep a.k a.ws hk) a.c
  have hl : ∀ x∈(sums a.k a.ws).map (fun x=>a.c+x), x<4294967296 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have hb := sums_bound a.k a.ws y hy
    omega
  intro x hx
  exact checkP_sound hr ht hl hc (a.c+x) (List.mem_map.mpr ⟨x,hx,rfl⟩)

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
def tierThreshold (k : ℕ) := if k≤1 then 10 else 10^(2*(k-1))
set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
def tierSteps (k : ℕ) := if k=1 then 20 else if k=2 then 29 else if k=3 then 16 else if k=4 then 11 else 4

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
def tierTasks (k : ℕ) : List Task := tasks (tierThreshold k) k weights 0

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
def checkTierChunk (k lo len : ℕ) : Bool :=
    ((tierTasks k).drop lo |>.take len).all (checkTask (tierThreshold k) (tierSteps k))

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem checkTierChunk_join (k lo len len' : ℕ)
    (h : checkTierChunk k lo len = true)
    (h' : checkTierChunk k (lo+len) len' = true) : checkTierChunk k lo (len+len') = true := by
  unfold checkTierChunk at *
  rw [← List.drop_drop] at h'
  rw [List.take_add, List.all_append, h,h']
  rfl

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem tier_sound (k n : ℕ) (hlen : (tierTasks k).length ≤ n)
    (h : checkTierChunk k 0 n = true) : ∀ x∈sums k weights, ∃ j : ℕ, f^[j] x<tierThreshold k := by
  unfold checkTierChunk at h
  simp only [List.drop_zero, List.take_of_length_le hlen] at h
  have hgood : ∀ a∈tierTasks k, a.Good (tierThreshold k) := by
    intro a ha
    exact checkTask_sound _ _ a (List.all_eq_true.mp h a ha)
  intro x hx
  have he := tasks_cover (tierThreshold k) k weights 0 hgood x hx
  simpa only [Nat.zero_add] using he

end PackedPowertrain

namespace PackedPowertrain

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier1_c0 : checkTierChunk 1 0 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier1_verified : ∀ x∈sums 1 weights, ∃ j : ℕ, f^[j] x<tierThreshold 1 := tier_sound 1 1 (by decide) tier1_c0
end PackedPowertrain

namespace PackedPowertrain

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier2_c0 : checkTierChunk 2 0 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier2_verified : ∀ x∈sums 2 weights, ∃ j : ℕ, f^[j] x<tierThreshold 2 := tier_sound 2 1 (by decide) tier2_c0
end PackedPowertrain

namespace PackedPowertrain

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier3_c0 : checkTierChunk 3 0 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier3_verified : ∀ x∈sums 3 weights, ∃ j : ℕ, f^[j] x<tierThreshold 3 := tier_sound 3 1 (by decide) tier3_c0
end PackedPowertrain

namespace PackedPowertrain

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_c0 : checkTierChunk 4 0 2 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_c2 : checkTierChunk 4 2 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_c3 : checkTierChunk 4 3 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_c4 : checkTierChunk 4 4 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_c5 : checkTierChunk 4 5 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_c6 : checkTierChunk 4 6 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_c7 : checkTierChunk 4 7 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_c8 : checkTierChunk 4 8 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_c9 : checkTierChunk 4 9 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_c10 : checkTierChunk 4 10 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_c11 : checkTierChunk 4 11 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_c12 : checkTierChunk 4 12 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_c13 : checkTierChunk 4 13 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_c14 : checkTierChunk 4 14 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_c15 : checkTierChunk 4 15 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_j2_2 : checkTierChunk 4 2 2 = true := checkTierChunk_join 4 2 1 1 tier4_c2 tier4_c3
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_j0_4 : checkTierChunk 4 0 4 = true := checkTierChunk_join 4 0 2 2 tier4_c0 tier4_j2_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_j4_2 : checkTierChunk 4 4 2 = true := checkTierChunk_join 4 4 1 1 tier4_c4 tier4_c5
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_j6_2 : checkTierChunk 4 6 2 = true := checkTierChunk_join 4 6 1 1 tier4_c6 tier4_c7
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_j4_4 : checkTierChunk 4 4 4 = true := checkTierChunk_join 4 4 2 2 tier4_j4_2 tier4_j6_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_j0_8 : checkTierChunk 4 0 8 = true := checkTierChunk_join 4 0 4 4 tier4_j0_4 tier4_j4_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_j8_2 : checkTierChunk 4 8 2 = true := checkTierChunk_join 4 8 1 1 tier4_c8 tier4_c9
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_j10_2 : checkTierChunk 4 10 2 = true := checkTierChunk_join 4 10 1 1 tier4_c10 tier4_c11
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_j8_4 : checkTierChunk 4 8 4 = true := checkTierChunk_join 4 8 2 2 tier4_j8_2 tier4_j10_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_j12_2 : checkTierChunk 4 12 2 = true := checkTierChunk_join 4 12 1 1 tier4_c12 tier4_c13
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_j14_2 : checkTierChunk 4 14 2 = true := checkTierChunk_join 4 14 1 1 tier4_c14 tier4_c15
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_j12_4 : checkTierChunk 4 12 4 = true := checkTierChunk_join 4 12 2 2 tier4_j12_2 tier4_j14_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_j8_8 : checkTierChunk 4 8 8 = true := checkTierChunk_join 4 8 4 4 tier4_j8_4 tier4_j12_4
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_j0_16 : checkTierChunk 4 0 16 = true := checkTierChunk_join 4 0 8 8 tier4_j0_8 tier4_j8_8
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier4_verified : ∀ x∈sums 4 weights, ∃ j : ℕ, f^[j] x<tierThreshold 4 := tier_sound 4 16 (by decide) tier4_j0_16
end PackedPowertrain

namespace PackedPowertrain

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c0 : checkTierChunk 5 0 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c1 : checkTierChunk 5 1 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c2 : checkTierChunk 5 2 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c3 : checkTierChunk 5 3 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c4 : checkTierChunk 5 4 8 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c12 : checkTierChunk 5 12 8 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c20 : checkTierChunk 5 20 8 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c28 : checkTierChunk 5 28 8 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c36 : checkTierChunk 5 36 5 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c41 : checkTierChunk 5 41 3 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c44 : checkTierChunk 5 44 3 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c47 : checkTierChunk 5 47 2 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c49 : checkTierChunk 5 49 2 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c51 : checkTierChunk 5 51 2 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c53 : checkTierChunk 5 53 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c54 : checkTierChunk 5 54 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c55 : checkTierChunk 5 55 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c56 : checkTierChunk 5 56 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c57 : checkTierChunk 5 57 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c58 : checkTierChunk 5 58 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c59 : checkTierChunk 5 59 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c60 : checkTierChunk 5 60 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c61 : checkTierChunk 5 61 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c62 : checkTierChunk 5 62 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c63 : checkTierChunk 5 63 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c64 : checkTierChunk 5 64 8 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c72 : checkTierChunk 5 72 8 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c80 : checkTierChunk 5 80 8 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c88 : checkTierChunk 5 88 8 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c96 : checkTierChunk 5 96 5 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c101 : checkTierChunk 5 101 3 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c104 : checkTierChunk 5 104 3 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c107 : checkTierChunk 5 107 2 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c109 : checkTierChunk 5 109 2 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c111 : checkTierChunk 5 111 2 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c113 : checkTierChunk 5 113 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c114 : checkTierChunk 5 114 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c115 : checkTierChunk 5 115 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c116 : checkTierChunk 5 116 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c117 : checkTierChunk 5 117 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c118 : checkTierChunk 5 118 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c119 : checkTierChunk 5 119 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c120 : checkTierChunk 5 120 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c121 : checkTierChunk 5 121 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c122 : checkTierChunk 5 122 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c123 : checkTierChunk 5 123 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c124 : checkTierChunk 5 124 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_c125 : checkTierChunk 5 125 1 = true := by decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j1_2 : checkTierChunk 5 1 2 = true := checkTierChunk_join 5 1 1 1 tier5_c1 tier5_c2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j0_3 : checkTierChunk 5 0 3 = true := checkTierChunk_join 5 0 1 2 tier5_c0 tier5_j1_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j4_16 : checkTierChunk 5 4 16 = true := checkTierChunk_join 5 4 8 8 tier5_c4 tier5_c12
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j3_17 : checkTierChunk 5 3 17 = true := checkTierChunk_join 5 3 1 16 tier5_c3 tier5_j4_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j0_20 : checkTierChunk 5 0 20 = true := checkTierChunk_join 5 0 3 17 tier5_j0_3 tier5_j3_17
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j28_13 : checkTierChunk 5 28 13 = true := checkTierChunk_join 5 28 8 5 tier5_c28 tier5_c36
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j20_21 : checkTierChunk 5 20 21 = true := checkTierChunk_join 5 20 8 13 tier5_c20 tier5_j28_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j44_5 : checkTierChunk 5 44 5 = true := checkTierChunk_join 5 44 3 2 tier5_c44 tier5_c47
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j41_8 : checkTierChunk 5 41 8 = true := checkTierChunk_join 5 41 3 5 tier5_c41 tier5_j44_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j20_29 : checkTierChunk 5 20 29 = true := checkTierChunk_join 5 20 21 8 tier5_j20_21 tier5_j41_8
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j0_49 : checkTierChunk 5 0 49 = true := checkTierChunk_join 5 0 20 29 tier5_j0_20 tier5_j20_29
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j51_3 : checkTierChunk 5 51 3 = true := checkTierChunk_join 5 51 2 1 tier5_c51 tier5_c53
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j49_5 : checkTierChunk 5 49 5 = true := checkTierChunk_join 5 49 2 3 tier5_c49 tier5_j51_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j55_2 : checkTierChunk 5 55 2 = true := checkTierChunk_join 5 55 1 1 tier5_c55 tier5_c56
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j54_3 : checkTierChunk 5 54 3 = true := checkTierChunk_join 5 54 1 2 tier5_c54 tier5_j55_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j49_8 : checkTierChunk 5 49 8 = true := checkTierChunk_join 5 49 5 3 tier5_j49_5 tier5_j54_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j58_2 : checkTierChunk 5 58 2 = true := checkTierChunk_join 5 58 1 1 tier5_c58 tier5_c59
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j57_3 : checkTierChunk 5 57 3 = true := checkTierChunk_join 5 57 1 2 tier5_c57 tier5_j58_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j61_2 : checkTierChunk 5 61 2 = true := checkTierChunk_join 5 61 1 1 tier5_c61 tier5_c62
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j60_3 : checkTierChunk 5 60 3 = true := checkTierChunk_join 5 60 1 2 tier5_c60 tier5_j61_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j57_6 : checkTierChunk 5 57 6 = true := checkTierChunk_join 5 57 3 3 tier5_j57_3 tier5_j60_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j49_14 : checkTierChunk 5 49 14 = true := checkTierChunk_join 5 49 8 6 tier5_j49_8 tier5_j57_6
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j0_63 : checkTierChunk 5 0 63 = true := checkTierChunk_join 5 0 49 14 tier5_j0_49 tier5_j49_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j64_16 : checkTierChunk 5 64 16 = true := checkTierChunk_join 5 64 8 8 tier5_c64 tier5_c72
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j63_17 : checkTierChunk 5 63 17 = true := checkTierChunk_join 5 63 1 16 tier5_c63 tier5_j64_16
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j88_13 : checkTierChunk 5 88 13 = true := checkTierChunk_join 5 88 8 5 tier5_c88 tier5_c96
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j80_21 : checkTierChunk 5 80 21 = true := checkTierChunk_join 5 80 8 13 tier5_c80 tier5_j88_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j63_38 : checkTierChunk 5 63 38 = true := checkTierChunk_join 5 63 17 21 tier5_j63_17 tier5_j80_21
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j104_5 : checkTierChunk 5 104 5 = true := checkTierChunk_join 5 104 3 2 tier5_c104 tier5_c107
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j101_8 : checkTierChunk 5 101 8 = true := checkTierChunk_join 5 101 3 5 tier5_c101 tier5_j104_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j111_3 : checkTierChunk 5 111 3 = true := checkTierChunk_join 5 111 2 1 tier5_c111 tier5_c113
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j109_5 : checkTierChunk 5 109 5 = true := checkTierChunk_join 5 109 2 3 tier5_c109 tier5_j111_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j101_13 : checkTierChunk 5 101 13 = true := checkTierChunk_join 5 101 8 5 tier5_j101_8 tier5_j109_5
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j63_51 : checkTierChunk 5 63 51 = true := checkTierChunk_join 5 63 38 13 tier5_j63_38 tier5_j101_13
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j115_2 : checkTierChunk 5 115 2 = true := checkTierChunk_join 5 115 1 1 tier5_c115 tier5_c116
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j114_3 : checkTierChunk 5 114 3 = true := checkTierChunk_join 5 114 1 2 tier5_c114 tier5_j115_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j118_2 : checkTierChunk 5 118 2 = true := checkTierChunk_join 5 118 1 1 tier5_c118 tier5_c119
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j117_3 : checkTierChunk 5 117 3 = true := checkTierChunk_join 5 117 1 2 tier5_c117 tier5_j118_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j114_6 : checkTierChunk 5 114 6 = true := checkTierChunk_join 5 114 3 3 tier5_j114_3 tier5_j117_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j121_2 : checkTierChunk 5 121 2 = true := checkTierChunk_join 5 121 1 1 tier5_c121 tier5_c122
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j120_3 : checkTierChunk 5 120 3 = true := checkTierChunk_join 5 120 1 2 tier5_c120 tier5_j121_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j124_2 : checkTierChunk 5 124 2 = true := checkTierChunk_join 5 124 1 1 tier5_c124 tier5_c125
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j123_3 : checkTierChunk 5 123 3 = true := checkTierChunk_join 5 123 1 2 tier5_c123 tier5_j124_2
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j120_6 : checkTierChunk 5 120 6 = true := checkTierChunk_join 5 120 3 3 tier5_j120_3 tier5_j123_3
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j114_12 : checkTierChunk 5 114 12 = true := checkTierChunk_join 5 114 6 6 tier5_j114_6 tier5_j120_6
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j63_63 : checkTierChunk 5 63 63 = true := checkTierChunk_join 5 63 51 12 tier5_j63_51 tier5_j114_12
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_j0_126 : checkTierChunk 5 0 126 = true := checkTierChunk_join 5 0 63 63 tier5_j0_63 tier5_j63_63
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
theorem tier5_verified : ∀ x∈sums 5 weights, ∃ j : ℕ, f^[j] x<tierThreshold 5 := tier_sound 5 126 (by decide) tier5_j0_126
end PackedPowertrain

namespace PackedPowertrain

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem tier_lift (k : ℕ)
    (h : ∀ x∈sums k weights, ∃ j : ℕ, f^[j] x<tierThreshold k)
    (hbelow : ∀ n<tierThreshold k, ∃ j : ℕ, f^[j] n<10) :
    ∀ n<10^(2*k), ∃ j : ℕ, f^[j] n<10 := by
  intro n hn
  obtain ⟨j,hj⟩ := h (f n) (f_mem_sums k n hn)
  obtain ⟨i,hi⟩ := hbelow (f^[j] (f n)) hj
  exact ⟨i+(j+1),by rw [Function.iterate_add_apply,Function.iterate_succ_apply]; exact hi⟩

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem below1 : ∀ n<10^(2*1), ∃ j : ℕ, f^[j] n<10 :=
  tier_lift 1 tier1_verified (fun n hn=>⟨0,hn⟩)
set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem below2 : ∀ n<10^(2*2), ∃ j : ℕ, f^[j] n<10 :=
  tier_lift 2 tier2_verified below1
set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem below3 : ∀ n<10^(2*3), ∃ j : ℕ, f^[j] n<10 :=
  tier_lift 3 tier3_verified below2
set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem below4 : ∀ n<10^(2*4), ∃ j : ℕ, f^[j] n<10 :=
  tier_lift 4 tier4_verified below3
set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem below5 : ∀ n<10^(2*5), ∃ j : ℕ, f^[j] n<10 :=
  tier_lift 5 tier5_verified below4

set_option maxHeartbeats 200000 in
set_option maxRecDepth 4000 in
theorem powertrain_converges : ∀ n : ℕ, ∃ k : ℕ, f^[k] n<10 :=
  reduce_to_finite below5
end PackedPowertrain

namespace PackedPowertrain
theorem pw_eq_upstream (l : List ℕ) : pw l = OMA.S_oeis_a226135.pw l := by
  match l with
  | [] => rfl
  | [a] => rfl
  | a::b::t => simp only [pw,OMA.S_oeis_a226135.pw,pw_eq_upstream t]

theorem f_eq_upstream : f = OMA.S_oeis_a226135.f := by
  funext n
  exact pw_eq_upstream (Nat.digits 10 n).reverse
end PackedPowertrain

theorem OMA.solution : type_of% @OMA.S_oeis_a226135.main := by
  change ∀ n : ℕ, ∃ k : ℕ, OMA.S_oeis_a226135.f^[k] n < 10
  rw [← PackedPowertrain.f_eq_upstream]
  exact PackedPowertrain.powertrain_converges
