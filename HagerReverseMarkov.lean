import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Polynomial

open scoped BigOperators
open Polynomial Finset

namespace HagerReverseMarkov

noncomputable section

abbrev Poly := Polynomial ℝ

def integral (a b : ℝ) (p : Poly) : ℝ := ∫ x in a..b, p.eval x

def Exact {N : ℕ} (x w : Fin N → ℝ) (d : ℕ) : Prop :=
  ∀ p : Poly, p.natDegree ≤ d → integral (-1) 1 p = ∑ i, w i * p.eval (x i)

private theorem eval_integrable (p : Poly) (a b : ℝ) :
    IntervalIntegrable (fun x => p.eval x) MeasureTheory.volume a b :=
  p.continuous.intervalIntegrable a b

private theorem integral_add (a b : ℝ) (p q : Poly) :
    integral a b (p + q) = integral a b p + integral a b q := by
  simpa only [integral, eval_add] using
    intervalIntegral.integral_add (eval_integrable p a b) (eval_integrable q a b)

private theorem integral_sub (a b : ℝ) (p q : Poly) :
    integral a b (p - q) = integral a b p - integral a b q := by
  simpa only [integral, eval_sub] using
    intervalIntegral.integral_sub (eval_integrable p a b) (eval_integrable q a b)

private theorem integral_scale (a b c : ℝ) (p : Poly) :
    integral a b (C c * p) = c * integral a b p := by
  simp [integral, intervalIntegral.integral_const_mul]

private theorem integral_one (a b : ℝ) : integral a b 1 = b - a := by
  simp [integral]

private theorem integral_split (a b c : ℝ) (p : Poly) :
    integral a b p + integral b c p = integral a c p :=
  intervalIntegral.integral_add_adjacent_intervals (eval_integrable p a b)
    (eval_integrable p b c)

private theorem integral_mono (a b : ℝ) (hab : a ≤ b) (p q : Poly)
    (hpq : ∀ t ∈ Set.Icc a b, p.eval t ≤ q.eval t) : integral a b p ≤ integral a b q :=
  intervalIntegral.integral_mono_on hab (eval_integrable p a b) (eval_integrable q a b) hpq

private theorem integral_derivative (a b : ℝ) (p : Poly) :
    integral a b p.derivative = p.eval b - p.eval a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (eval_integrable p.derivative a b)
  intro x _
  exact p.hasDerivAt x

private theorem integral_parts (a b : ℝ) (p q : Poly) :
    integral a b (p * q.derivative) =
      p.eval b * q.eval b - p.eval a * q.eval a - integral a b (p.derivative * q) := by
  have h := integral_derivative a b (p * q)
  rw [derivative_mul, integral_add, eval_mul, eval_mul] at h
  linarith

private theorem integral_sq_nonneg (a b : ℝ) (hab : a ≤ b) (p : Poly) :
    0 ≤ integral a b (p ^ 2) := by
  apply intervalIntegral.integral_nonneg hab
  intro x _
  rw [eval_pow]
  positivity

private theorem integral_sq_mono (a b c d : ℝ) (hab : a ≤ b) (_hbc : b ≤ c)
    (hcd : c ≤ d) (p : Poly) : integral b c (p ^ 2) ≤ integral a d (p ^ 2) := by
  have hl := integral_sq_nonneg a b hab p
  have hr := integral_sq_nonneg c d hcd p
  have h₁ := integral_split a b c (p ^ 2)
  have h₂ := integral_split a c d (p ^ 2)
  linarith

private theorem integral_sq_bound (a b : ℝ) (hab : a ≤ b) (p : Poly) :
    (integral a b p)^2 ≤ (b - a) * integral a b (p ^ 2) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [integral]
  let c := integral a b p / (b - a)
  have h := integral_sq_nonneg a b hab (p - C c)
  rw [show (p - C c)^2 = p^2 - C (2 * c) * p + C (c^2) * 1 by
    simp only [mul_one, map_mul, map_ofNat, map_pow]
    ring] at h
  rw [integral_add, integral_sub, integral_scale, integral_scale, integral_one] at h
  have he : c * (b - a) = integral a b p := by
    dsimp [c]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')
  have h' := mul_nonneg h (sub_nonneg.mpr hab)
  linear_combination h' + (c * (b - a) - integral a b p) * he

private theorem exact_weight {N d : ℕ} {x w : Fin N → ℝ} (hx : Function.Injective x)
    (hex : Exact x w d) (hd : 2 * (N - 1) ≤ d) (i : Fin N) :
    integral (-1) 1 (Lagrange.basis univ x i ^ 2) = w i := by
  rw [hex]
  · rw [sum_eq_single i]
    · simp [Lagrange.eval_basis_self hx.injOn (mem_univ i)]
    · intro j _ hji
      simp [Lagrange.eval_basis_of_ne hji.symm (mem_univ j)]
    · simp
  · rw [natDegree_pow, Lagrange.natDegree_basis hx.injOn (mem_univ i), card_univ, Fintype.card_fin]
    omega

private theorem exact_weight_nonneg {N d : ℕ} {x w : Fin N → ℝ} (hx : Function.Injective x)
    (hex : Exact x w d) (hd : 2 * (N - 1) ≤ d) (i : Fin N) : 0 ≤ w i := by
  rw [← exact_weight hx hex hd i]
  exact integral_sq_nonneg _ _ (by norm_num) _

private theorem derivative_sq_integral {N d : ℕ} {x w : Fin N → ℝ}
    (hx : Function.Injective x) (hex : Exact x w d) (hd : 2 * (N - 1) ≤ d)
    {p : Poly} (hp : p.natDegree ≤ N) (hb : ∀ i, |p.derivative.eval (x i)| ≤ 1) :
    integral (-1) 1 (p.derivative ^ 2) ≤ 2 := by
  have hdeg := natDegree_derivative_le p
  have hq : (p.derivative ^ 2).natDegree ≤ d := by
    rw [natDegree_pow]
    omega
  rw [hex _ hq]
  calc
    _ ≤ ∑ i, w i * (1 : ℝ) := by
      apply sum_le_sum
      intro i _
      rw [eval_pow]
      apply mul_le_mul_of_nonneg_left _ (exact_weight_nonneg hx hex hd i)
      have hi := hb i
      rw [abs_le] at hi
      nlinarith [mul_nonneg (sub_nonneg.mpr hi.2) (by linarith [hi.1] : (0 : ℝ) ≤ 1 + p.derivative.eval (x i))]
    _ = 2 := by
      have h := hex (1 : Poly) (by simp)
      rw [integral_one] at h
      norm_num at h ⊢
      exact h.symm

private theorem eval_sq_bound (p : Poly) (hp : p.eval (-1) = 0) {t : ℝ}
    (ht₁ : -1 ≤ t) (ht₂ : t ≤ 1) (hq : integral (-1) 1 (p.derivative ^ 2) ≤ 2) :
    (p.eval t)^2 ≤ 2 * (1 + t) := by
  have h := integral_sq_bound (-1) t ht₁ p.derivative
  rw [integral_derivative, hp, sub_zero] at h
  have h' := integral_sq_mono (-1) (-1) t 1 le_rfl ht₁ ht₂ p.derivative
  have h'' := mul_le_mul_of_nonneg_left (h'.trans hq) (sub_nonneg.mpr ht₁)
  linarith

/-- The degree of exactness used here is the Gauss–Radau degree, `2N - 2`. -/
theorem radau_bound {N : ℕ} {x w : Fin N → ℝ} (hx : Function.Injective x)
    (hmem : ∀ i, x i ∈ Set.Icc (-1) 1) (hex : Exact x w (2 * (N - 1)))
    {p : Poly} (hp : p.natDegree ≤ N) (hz : p.eval (-1) = 0)
    (hb : ∀ i, |p.derivative.eval (x i)| ≤ 1) (i : Fin N) : |p.eval (x i)| ≤ 2 := by
  have h := eval_sq_bound p hz (hmem i).1 (hmem i).2
    (derivative_sq_integral hx hex le_rfl hp hb)
  rw [abs_le]
  constructor <;> nlinarith [(hmem i).2]

private abbrev nodePoly {N : ℕ} (x : Fin N → ℝ) : Poly := Lagrange.nodal univ x

private abbrev omitNode {N : ℕ} (x : Fin N → ℝ) (i : Fin N) : Poly :=
  Lagrange.nodal (univ.erase i) x

private def boundary : Poly := 1 - X ^ 2

@[simp] private theorem eval_boundary (t : ℝ) : boundary.eval t = 1 - t^2 := by
  simp [boundary]

@[simp] private theorem eval_boundary_deriv (t : ℝ) : boundary.derivative.eval t = -2 * t := by
  simp [boundary, derivative_pow]

private theorem degree_boundary : boundary.natDegree ≤ 2 := by
  unfold boundary
  exact (natDegree_sub_le 1 (X ^ 2 : Poly)).trans (by simp)

@[simp] private theorem degree_nodePoly {N : ℕ} (x : Fin N → ℝ) :
    (nodePoly x).natDegree = N := by simp [Lagrange.natDegree_nodal]

@[simp] private theorem degree_omitNode {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    (omitNode x i).natDegree = N - 1 := by
  simp [Lagrange.natDegree_nodal, card_erase_of_mem (mem_univ i)]

@[simp] private theorem eval_nodePoly {N : ℕ} (x : Fin N → ℝ) (i : Fin N) :
    (nodePoly x).eval (x i) = 0 := Lagrange.eval_nodal_at_node (mem_univ _)

private theorem eval_omit_ne {N : ℕ} (x : Fin N → ℝ) {i j : Fin N} (h : j ≠ i) :
    (omitNode x i).eval (x j) = 0 := Lagrange.eval_nodal_at_node (by simp [h])

private theorem eval_omit_self_ne_zero {N : ℕ} {x : Fin N → ℝ} (hx : Function.Injective x)
    (i : Fin N) : (omitNode x i).eval (x i) ≠ 0 := by
  apply Lagrange.eval_nodal_not_at_node
  intro j hj h
  exact (mem_erase.mp hj).1 (hx h).symm

private theorem degree_omit_sub {n : ℕ} (x : Fin (n+2) → ℝ) (i j : Fin (n+2)) :
    (omitNode x i - omitNode x j).natDegree ≤ n := by
  have hi : (omitNode x i).Monic := Lagrange.nodal_monic
  have hj : (omitNode x j).Monic := Lagrange.nodal_monic
  have hdeg : (omitNode x i).degree = (omitNode x j).degree := by
    simp [Lagrange.degree_nodal, card_erase_of_mem (mem_univ i), card_erase_of_mem (mem_univ j)]
  have h := degree_sub_lt_left hdeg hi.ne_zero (hi.trans hj.symm)
  by_contra! hcontra
  have hnz : omitNode x i - omitNode x j ≠ 0 := by
    intro he
    simp [he] at hcontra
  rw [degree_eq_natDegree hnz, degree_eq_natDegree hi.ne_zero, degree_omitNode] at h
  have h' : (omitNode x i - omitNode x j).natDegree < n+2-1 := WithBot.coe_lt_coe.mp h
  omega

private theorem exact_weight_pos {N d : ℕ} {x w : Fin N → ℝ} (hx : Function.Injective x)
    (hmem : ∀ i, x i ∈ Set.Icc (-1) 1) (hex : Exact x w d) (hd : 2 * (N - 1) ≤ d)
    (i : Fin N) : 0 < w i := by
  rw [← exact_weight hx hex hd i]
  apply intervalIntegral.integral_pos (by norm_num)
  · exact (Lagrange.basis univ x i ^ 2).continuous.continuousOn
  · intro t _
    simp only [eval_pow]
    positivity
  · refine ⟨x i, hmem i, ?_⟩
    simp [Lagrange.eval_basis_self hx.injOn (mem_univ i)]

private theorem orthogonal {n : ℕ} {x w : Fin (n+2) → ℝ} (hex : Exact x w (2*n+3))
    (q : Poly) (hq : q.natDegree ≤ n+1) : integral (-1) 1 (q * nodePoly x) = 0 := by
  rw [hex]
  · simp
  · exact (natDegree_mul_le).trans (by simp; omega)

private theorem root_equation {n : ℕ} {x w : Fin (n+2) → ℝ} (hx : Function.Injective x)
    (hmem : ∀ i, x i ∈ Set.Icc (-1) 1) (hex : Exact x w (2*n+3)) (i : Fin (n+2)) :
    (1 - x i ^ 2) * (omitNode x i).derivative.eval (x i) = x i * (omitNode x i).eval (x i) := by
  let p := omitNode x i
  let q := boundary * p ^ 2
  have hdeg : q.derivative.natDegree ≤ 2*n+3 := by
    have h₁ := natDegree_derivative_le q
    have h₂ : q.natDegree ≤ boundary.natDegree + (p ^ 2).natDegree := natDegree_mul_le
    rw [natDegree_pow] at h₂
    have h₃ := degree_boundary
    have h₄ : p.natDegree = n+1 := by dsimp [p]; simp
    omega
  have hzero : ∑ j, w j * q.derivative.eval (x j) = 0 := by
    rw [← hex _ hdeg, integral_derivative]
    norm_num [q, eval_mul]
  have heval (t : ℝ) : q.derivative.eval t =
      (-2 * t) * (p.eval t)^2 + (1-t^2) * (2 * p.eval t * p.derivative.eval t) := by
    simp [q, derivative_mul, derivative_pow, eval_mul]
  rw [sum_eq_single i] at hzero
  · have hw := (exact_weight_pos hx hmem hex (by omega) i).ne'
    have hp := eval_omit_self_ne_zero hx i
    have h : q.derivative.eval (x i) = 0 := (mul_eq_zero.mp hzero).resolve_left hw
    rw [heval] at h
    apply sub_eq_zero.mp
    have hm : p.eval (x i) * ((1 - x i ^ 2) * p.derivative.eval (x i) - x i * p.eval (x i)) = 0 := by
      linear_combination h / 2
    exact (mul_eq_zero.mp hm).resolve_left hp
  · intro j _ hji
    simp [heval, p, eval_omit_ne x hji]
  · simp

private theorem weight_energy {n : ℕ} {x w : Fin (n+2) → ℝ} (hex : Exact x w (2*n+3))
    (i j : Fin (n+2)) :
    w i * ((1 - x i^2) * ((nodePoly x).derivative.eval (x i))^2) =
      w j * ((1 - x j^2) * ((nodePoly x).derivative.eval (x j))^2) := by
  classical
  let p := nodePoly x
  let b := omitNode x i - omitNode x j
  let q := boundary * b
  have hb : b.natDegree ≤ n := degree_omit_sub x i j
  have hq : q.natDegree ≤ n+2 := natDegree_mul_le.trans (by have := degree_boundary; omega)
  have hq' : q.derivative.natDegree ≤ n+1 := (natDegree_derivative_le _).trans (by omega)
  have hqp : (q * p.derivative).natDegree ≤ 2*n+3 := natDegree_mul_le.trans (by
    have := natDegree_derivative_le p
    have : p.natDegree = n+2 := degree_nodePoly x
    omega)
  have h := integral_parts (-1) 1 q p
  have : integral (-1) 1 (q.derivative * p) = 0 := orthogonal hex _ hq'
  rw [this] at h
  norm_num [q, eval_mul] at h
  rw [hex _ hqp] at h
  have heval (k : Fin (n+2)) : w k * (q * p.derivative).eval (x k) =
      (if k = i then w i * ((1 - x i^2) * (p.derivative.eval (x i))^2) else 0) -
      (if k = j then w j * ((1 - x j^2) * (p.derivative.eval (x j))^2) else 0) := by
    simp only [eval_mul, eval_boundary, eval_sub, q, b]
    by_cases hki : k = i
    · subst k
      simp only [if_true]
      by_cases hij : i = j
      · subst j
        simp
      · rw [if_neg hij, eval_omit_ne x hij, sub_zero,
          Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i)]
        ring
    · by_cases hkj : k = j
      · subst k
        rw [if_neg hki, if_pos rfl, eval_omit_ne x hki, zero_sub, zero_sub,
          Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ j)]
        ring
      · simp [hki, hkj, eval_omit_ne x hki, eval_omit_ne x hkj]
  have hfinal : ∑ k, w k * (q * p.derivative).eval (x k) = 0 := by
    simpa only [q, eval_mul, eval_boundary] using h
  simp_rw [heval] at hfinal
  simpa [sum_sub_distrib, sub_eq_zero, p] using hfinal

private theorem degree_drop (p q : Poly) {m : ℕ} (hp : p.natDegree ≤ m+1)
    (hq : q.Monic) (hd : q.natDegree = m+1) :
    (p - C (p.coeff (m+1)) * q).natDegree ≤ m := by
  rw [natDegree_le_iff_degree_le, degree_le_iff_coeff_zero]
  intro k hk
  rw [coeff_sub, coeff_C_mul]
  have hk' : m < k := WithBot.coe_lt_coe.mp hk
  rcases (show m+1 = k ∨ m+1 < k by omega) with rfl | hlt
  · have hq' : q.coeff (m+1) = 1 := by rw [← hd, coeff_natDegree, hq]
    rw [hq']
    ring
  · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hlt),
      coeff_eq_zero_of_natDegree_lt (show q.natDegree < k by omega)]
    ring

private theorem nodeODE {n : ℕ} {x w : Fin (n+2) → ℝ} (hx : Function.Injective x)
    (hmem : ∀ i, x i ∈ Set.Icc (-1) 1) (hex : Exact x w (2*n+3)) :
    ∃ c : ℝ, (boundary * (nodePoly x).derivative).derivative = C c * nodePoly x := by
  let p := nodePoly x
  let s := (boundary * p.derivative).derivative
  have hp : p.natDegree = n+2 := degree_nodePoly x
  have hs : s.natDegree ≤ n+2 := by
    have h := natDegree_derivative_le (boundary * p.derivative)
    have h' := natDegree_mul_le (p := boundary) (q := p.derivative)
    have h'' := natDegree_derivative_le p
    have hb := degree_boundary
    dsimp [s]
    omega
  refine ⟨s.coeff (n+2), sub_eq_zero.mp ?_⟩
  apply Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero univ hx.injOn
  · have h := degree_drop s p hs Lagrange.nodal_monic hp
    refine lt_of_le_of_lt (degree_le_of_natDegree_le h) ?_
    simp only [card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self (n + 1))
  · intro i _
    have h := root_equation hx hmem hex i
    have hfactor : p = (X - C (x i)) * omitNode x i := Lagrange.nodal_eq_mul_nodal_erase (mem_univ i)
    have h₁ : p.derivative.eval (x i) = (omitNode x i).eval (x i) :=
      Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ i)
    have h₂ : p.derivative.derivative.eval (x i) = 2 * (omitNode x i).derivative.eval (x i) := by
      rw [hfactor]
      simp [derivative_mul]
      ring
    simp only [eval_sub, eval_mul, eval_C, eval_nodePoly, mul_zero, sub_zero]
    change s.eval (x i) = 0
    simp only [s, derivative_mul, eval_add, eval_mul, eval_boundary_deriv, eval_boundary, h₁, h₂]
    linear_combination 2 * h

private theorem energy_le {p : Poly} {c a b : ℝ}
    (hode : (boundary * p.derivative).derivative = C c * p)
    (ha : 0 ≤ a) (hab : a ≤ b) (hpa : p.eval a = 0) (hpb : p.eval b = 0) :
    (1 - a^2) * (p.derivative.eval a)^2 ≤ (1 - b^2) * (p.derivative.eval b)^2 := by
  let e := boundary * p.derivative ^ 2 - C c * p^2
  have he (t : ℝ) : e.derivative.eval t = 2*t*(p.derivative.eval t)^2 := by
    have h := congrArg (eval t) hode
    simp only [derivative_mul, eval_add, eval_mul, eval_boundary_deriv, eval_boundary, eval_C] at h
    simp [e, derivative_mul, derivative_pow]
    linear_combination 2 * (p.derivative.eval t) * h
  have h : 0 ≤ integral a b e.derivative := by
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    rw [he]
    exact mul_nonneg (mul_nonneg (by norm_num) (ha.trans ht.1)) (sq_nonneg _)
  rw [integral_derivative] at h
  simpa [e, hpa, hpb, sub_nonneg] using h

private theorem reflected_exact {N d : ℕ} {x w : Fin N → ℝ} (hex : Exact x w d) :
    Exact (fun i => -x i) w d := by
  intro p hp
  have hd : (p.comp (-X)).natDegree ≤ d := natDegree_comp_le.trans (by simpa)
  have he := hex _ hd
  simp only [eval_comp, eval_neg, eval_X] at he
  have hI : integral (-1) 1 (p.comp (-X)) = integral (-1) 1 p := by
    simpa [integral, eval_comp] using
      (intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := (1 : ℝ)) (f := fun t => p.eval t))
  rwa [hI] at he

private theorem reflected_node {n : ℕ} {x w : Fin (n+2) → ℝ} (hx : Function.Injective x)
    (hmem : ∀ i, x i ∈ Set.Icc (-1) 1) (hex : Exact x w (2*n+3)) (i : Fin (n+2)) :
    ∃ j, x j = -x i ∧ w j = w i := by
  let y : Fin (n+2) → ℝ := fun k => -x k
  have hy : Function.Injective y := fun _ _ h => hx (neg_injective h)
  have hR : Exact y w (2*n+3) := reflected_exact hex
  let q := Lagrange.basis univ y i
  have hq : q.natDegree = n+1 := by
    simp [q, Lagrange.natDegree_basis hy.injOn (mem_univ i)]
  have h := orthogonal hex q hq.le
  rw [hR _ (natDegree_mul_le.trans (by rw [hq, degree_nodePoly]; omega))] at h
  simp only [eval_mul] at h
  rw [sum_eq_single i] at h
  · rw [Lagrange.eval_basis_self hy.injOn (mem_univ i), one_mul] at h
    have hz := (mul_eq_zero.mp h).resolve_left (exact_weight_pos hx hmem hex (by omega) i).ne'
    have hj : ∃ j, x j = -x i := by
      by_contra! hc
      exact Lagrange.eval_nodal_not_at_node (fun j _ h => hc j h.symm) hz
    obtain ⟨j, hj⟩ := hj
    refine ⟨j, hj, ?_⟩
    rw [← exact_weight hx hex (by omega) j]
    rw [hR]
    · rw [sum_eq_single i]
      · simp [y, ← hj, Lagrange.eval_basis_self hx.injOn (mem_univ j)]
      · intro k _ hki
        obtain ⟨l, hl⟩ : ∃ l, x l = y k := by
          let r := Lagrange.basis univ y k
          have hr : r.natDegree = n+1 := by
            simp [r, Lagrange.natDegree_basis hy.injOn (mem_univ k)]
          have hh := orthogonal hex r hr.le
          rw [hR _ (natDegree_mul_le.trans (by rw [hr, degree_nodePoly]; omega)),
            sum_eq_single k] at hh
          · simp only [eval_mul, r, Lagrange.eval_basis_self hy.injOn (mem_univ k), one_mul] at hh
            have hz' := (mul_eq_zero.mp hh).resolve_left (exact_weight_pos hx hmem hex (by omega) k).ne'
            by_contra! hc
            exact Lagrange.eval_nodal_not_at_node (fun l _ h => hc l h.symm) hz'
          · intro l _ hlk
            simp [r, Lagrange.eval_basis_of_ne hlk.symm (mem_univ l)]
          · simp
        have hjl : j ≠ l := by
          intro he
          subst l
          exact hki (hy (hl.symm.trans hj))
        simp [← hl, Lagrange.eval_basis_of_ne hjl (mem_univ l)]
      · simp
    · rw [natDegree_pow, Lagrange.natDegree_basis hx.injOn (mem_univ j), card_univ, Fintype.card_fin]
      omega
  · intro j _ hji
    simp [q, Lagrange.eval_basis_of_ne hji.symm (mem_univ j)]
  · simp

private theorem min_endpoint_weight {n : ℕ} {x w : Fin (n+2) → ℝ}
    (hx : StrictMono x) (hmem : ∀ i, x i ∈ Set.Ioo (-1) 1) (hex : Exact x w (2*n+3))
    (i : Fin (n+2)) : w (Fin.last (n+1)) ≤ w i := by
  let a := Fin.last (n+1)
  have hm k : x k ∈ Set.Icc (-1) 1 := ⟨(hmem k).1.le, (hmem k).2.le⟩
  obtain ⟨c, hc⟩ := nodeODE hx.injective hm hex
  obtain ⟨j, hj, hjw⟩ : ∃ j, 0 ≤ x j ∧ w j = w i := by
    by_cases h : 0 ≤ x i
    · exact ⟨i, h, rfl⟩
    · obtain ⟨j, hj, hw⟩ := reflected_node hx.injective hm hex i
      exact ⟨j, by rw [hj]; linarith, hw⟩
  have hxja : x j ≤ x a := hx.monotone (Fin.le_last j)
  have he := energy_le hc hj hxja (eval_nodePoly x j) (eval_nodePoly x a)
  have hw := weight_energy hex a j
  have hjpos := exact_weight_pos hx.injective hm hex (by omega) j
  have hpos : 0 < (1 - x a ^ 2) * ((nodePoly x).derivative.eval (x a))^2 := by
    rw [Lagrange.eval_nodal_derivative_eval_node_eq (mem_univ a)]
    exact mul_pos (by nlinarith [(hmem a).1, (hmem a).2])
      (sq_pos_of_ne_zero (eval_omit_self_ne_zero hx.injective a))
  rw [← hjw]
  apply le_of_mul_le_mul_right _ hpos
  exact hw.le.trans (mul_le_mul_of_nonneg_left he hjpos.le)

private theorem basis_ge_one_on_tail {n : ℕ} {x : Fin (n+2) → ℝ}
    (hx : StrictMono x) {t : ℝ} (ht : x (Fin.last (n+1)) ≤ t) :
    1 ≤ (Lagrange.basis univ x (Fin.last (n+1))).eval t := by
  let a := Fin.last (n+1)
  rw [Lagrange.basis, eval_prod]
  apply Finset.one_le_prod
  intro j hj
  have hja : j < a := lt_of_le_of_ne (Fin.le_last j) (mem_erase.mp hj).1
  have hpos := sub_pos.mpr (hx hja)
  simp [Lagrange.basisDivisor, eval_mul, ← div_eq_inv_mul]
  apply (le_div_iff₀ hpos).mpr
  linarith

private theorem tail_length_le_weight {n : ℕ} {x w : Fin (n+2) → ℝ}
    (hx : StrictMono x) (hmem : ∀ i, x i ∈ Set.Ioo (-1) 1) (hex : Exact x w (2*n+3))
    (i : Fin (n+2)) : 1 - x (Fin.last (n+1)) ≤ w i := by
  let a := Fin.last (n+1)
  let l := Lagrange.basis univ x a
  have h1 := integral_mono (x a) 1 (hmem a).2.le 1 (l^2) (by
    intro t ht
    have hh := basis_ge_one_on_tail hx ht.1
    simp only [eval_one, eval_pow, l, a]
    nlinarith)
  rw [integral_one] at h1
  have h2 := integral_sq_mono (-1) (x a) 1 1 (hmem a).1.le (hmem a).2.le le_rfl l
  rw [exact_weight hx.injective hex (by omega)] at h2
  exact h1.trans (h2.trans (min_endpoint_weight hx hmem hex i))

private theorem root_gap {n : ℕ} {x w : Fin (n+2) → ℝ} (hx : StrictMono x)
    (hmem : ∀ i, x i ∈ Set.Ioo (-1) 1) (hex : Exact x w (2*n+3))
    (i : Fin (n+2)) (hi : i ≠ Fin.last (n+1)) :
    1 - x (Fin.last (n+1))^2 ≤ x (Fin.last (n+1)) * (x (Fin.last (n+1)) - x i) := by
  let a := Fin.last (n+1)
  let s : Finset (Fin (n+2)) := univ.erase a
  let d := Lagrange.nodal (s.erase i) x
  have ha k (hk : k ∈ s) : 0 < x a - x k :=
    sub_pos.mpr (hx (lt_of_le_of_ne (Fin.le_last k) (mem_erase.mp hk).1))
  have hd : 0 < d.eval (x a) := by
    rw [Lagrange.eval_nodal]
    exact prod_pos fun k hk => ha k (mem_erase.mp hk).2
  have hd' : 0 ≤ d.derivative.eval (x a) := by
    rw [Lagrange.derivative_nodal, eval_finsetSum]
    apply sum_nonneg
    intro k _
    rw [Lagrange.eval_nodal]
    exact prod_nonneg fun j hj => (ha j (mem_erase.mp (mem_erase.mp hj).2).2).le
  have hf : omitNode x a = (X - C (x i)) * d :=
    Lagrange.nodal_eq_mul_nodal_erase (s := s) (by simp [s, a, hi])
  have h := root_equation hx.injective (fun k => ⟨(hmem k).1.le, (hmem k).2.le⟩) hex a
  rw [hf] at h
  simp only [eval_mul, eval_sub, eval_C, eval_X, derivative_mul, derivative_sub,
    derivative_X, derivative_C, sub_zero, eval_add, one_mul] at h
  have hb : 0 ≤ 1 - x a ^ 2 := by nlinarith [(hmem a).1, (hmem a).2]
  apply le_of_mul_le_mul_right _ hd
  nlinarith [mul_nonneg hb (mul_nonneg (ha i (by simp [s, a, hi])).le hd')]

private theorem integral_sum {ι : Type*} (a b : ℝ) (s : Finset ι) (p : ι → Poly) :
    integral a b (∑ i ∈ s, p i) = ∑ i ∈ s, integral a b (p i) := by
  simp only [integral, eval_finsetSum]
  exact intervalIntegral.integral_finsetSum fun i _ => eval_integrable (p i) a b

private theorem endpoint_bound {n : ℕ} {x w : Fin (n+2) → ℝ} (hx : StrictMono x)
    (hmem : ∀ i, x i ∈ Set.Ioo (-1) 1) (hex : Exact x w (2*n+3))
    {p : Poly} (hp : p.natDegree ≤ n+2) (hz : p.eval (-1) = 0)
    (hb : ∀ i, |p.derivative.eval (x i)| ≤ 1) :
    |p.eval (x (Fin.last (n+1)))| ≤ 1 + x (Fin.last (n+1)) := by
  let a := x (Fin.last (n+1))
  let l := fun i : Fin (n+2) => Lagrange.basis univ x i
  let u := fun i => integral (-1) a (l i)
  have ha₁ : -1 ≤ a := (hmem _).1.le
  have ha₂ : a ≤ 1 := (hmem _).2.le
  have hu (i) : 0 ≤ u i := by
    have hsum := integral_split (-1) a 1 (l i)
    have hwhole : integral (-1) 1 (l i) = w i := by
      rw [hex]
      · rw [sum_eq_single i]
        · simp [l, Lagrange.eval_basis_self hx.injective.injOn (mem_univ i)]
        · intro j _ hji
          simp [l, Lagrange.eval_basis_of_ne hji.symm (mem_univ j)]
        · simp
      · simp [l, Lagrange.natDegree_basis hx.injective.injOn (mem_univ i)]
        omega
    rw [hwhole] at hsum
    have hs := integral_sq_bound a 1 ha₂ (l i)
    have hs' := integral_sq_mono (-1) a 1 1 ha₁ ha₂ le_rfl (l i)
    rw [exact_weight hx.injective hex (by omega)] at hs'
    have hw := tail_length_le_weight hx hmem hex i
    have hw' : 0 ≤ w i := (sub_nonneg.mpr ha₂).trans hw
    have hprod := mul_le_mul (b := w i) hw hs' (integral_sq_nonneg a 1 ha₂ (l i)) hw'
    have ht : integral a 1 (l i) ≤ w i := by
      nlinarith [hs.trans hprod]
    change 0 ≤ integral (-1) a (l i)
    linarith
  have hsum : ∑ i, u i = 1 + a := by
    unfold u
    rw [← integral_sum]
    change integral (-1) a (∑ i, Lagrange.basis univ x i) = 1 + a
    rw [Lagrange.sum_basis hx.injective.injOn Finset.univ_nonempty, integral_one]
    ring
  have hp' : p.derivative.degree < (univ : Finset (Fin (n+2))).card := by
    have h := natDegree_derivative_le p
    apply lt_of_le_of_lt degree_le_natDegree
    exact_mod_cast (by simpa using (show p.derivative.natDegree < n+2 by omega))
  have hval : p.eval a = ∑ i, u i * p.derivative.eval (x i) := by
    conv_lhs =>
      rw [← sub_zero (p.eval a), ← hz, ← integral_derivative,
        Lagrange.eq_interpolate hx.injective.injOn hp', Lagrange.interpolate_apply,
        integral_sum]
    apply sum_congr rfl
    intro i _
    rw [integral_scale, mul_comm]
  change |p.eval a| ≤ 1 + a
  rw [hval, ← hsum]
  calc
    _ ≤ ∑ i, |u i * p.derivative.eval (x i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, abs_of_nonneg (hu i)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb i) (hu i)

private theorem gauss_bound_of_two_or_more {n : ℕ} {x w : Fin (n+2) → ℝ}
    (hx : StrictMono x) (hmem : ∀ i, x i ∈ Set.Ioo (-1) 1) (hex : Exact x w (2*n+3))
    {p : Poly} (hp : p.natDegree ≤ n+2) (hz : p.eval (-1) = 0)
    (hb : ∀ i, |p.derivative.eval (x i)| ≤ 1) (i : Fin (n+2)) :
    |p.eval (x i)| ≤ 1 + x (Fin.last (n+1)) := by
  let k := Fin.last (n+1)
  by_cases hi : i = k
  · subst i
    exact endpoint_bound hx hmem hex hp hz hb
  · have hg := root_gap hx hmem hex i hi
    have hgap := sub_nonneg.mpr (hx.monotone (Fin.le_last i))
    have hmul := mul_nonneg (sub_nonneg.mpr (hmem k).2.le) hgap
    have hq := derivative_sq_integral hx.injective hex (by omega) hp hb
    have hcs := eval_sq_bound p hz (hmem i).1.le (hmem i).2.le hq
    have hsq : (p.eval (x i)) ^ 2 ≤ (1 + x k)^2 := by
      change 1 - x k ^ 2 ≤ x k * (x k - x i) at hg
      nlinarith
    have hn : 0 ≤ 1 + x k := by linarith [(hmem k).1]
    change |p.eval (x i)| ≤ 1 + x k
    rw [abs_le]
    constructor <;> nlinarith

/-- Hager's sharp bound at the Gauss–Legendre nodes. The nodes and weights are
specified by the degree `2N - 1` of exactness of the Gauss–Legendre rule. -/
theorem gauss_bound (n : ℕ) {x w : Fin (n+1) → ℝ} (hx : StrictMono x)
    (hmem : ∀ i, x i ∈ Set.Ioo (-1) 1) (hex : Exact x w (2*n+1))
    {p : Poly} (hp : p.natDegree ≤ n+1) (hz : p.eval (-1) = 0)
    (hb : ∀ i, |p.derivative.eval (x i)| ≤ 1) (i : Fin (n+1)) :
    |p.eval (x i)| ≤ 1 + x (Fin.last n) := by
  cases n with
  | zero =>
    have hi : i = Fin.last 0 := by
      apply Fin.ext
      have := i.isLt
      simp only [Fin.val_last]
      omega
    have hd := natDegree_derivative_le p
    have hc : p.derivative = C (p.derivative.coeff 0) := eq_C_of_natDegree_le_zero (by omega)
    have h := integral_derivative (-1) (x i) p
    rw [hc, ← mul_one (C (p.derivative.coeff 0)), integral_scale, integral_one, hz, sub_zero] at h
    have hi' : 0 ≤ x i - -1 := by linarith [(hmem i).1]
    rw [← h, abs_mul, abs_of_nonneg hi', ← hi]
    have hx' := hb i
    rw [hc, eval_C] at hx'
    nlinarith [mul_nonneg (sub_nonneg.mpr hx') hi']
  | succ n =>
    exact gauss_bound_of_two_or_more hx hmem (by simpa [Nat.mul_succ] using hex) hp hz hb i

end

end HagerReverseMarkov

#print axioms HagerReverseMarkov.gauss_bound
#print axioms HagerReverseMarkov.radau_bound
