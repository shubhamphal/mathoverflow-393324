module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Zariski Density for Certain Subsemigroups (MathOverflow 393324)

We resolve in the negative MathOverflow question 393324 posed by Zestylemonzi
(https://mathoverflow.net/questions/393324): for every integer `d ≥ 3`, there exist a discrete
two-generator free Zariski-dense subgroup `Γ` of `GL(d, ℝ)` whose Frobenius-norm Poincare series
`∑_{x ∈ Γ} ‖x‖_F^{-s}` has strictly positive finite abscissa of convergence `δ` and diverges at
`s = δ`, together with a normal subgroup `N ◁ Γ` contained in `SL(d, ℝ)` (hence not Zariski dense
in `GL(d, ℝ)`) such that `∑_{x ∈ N} ‖x‖_F^{-δ} = ∞`.

The construction applies the scalar twist `ρ_t(w) = exp(t χ(w)) ρ₀(w)` along the symmetric
homomorphism `χ : F₂ → ℤ` to an explicit proximal unimodular Schottky pair
`A₀ = diag(exp(L_d v₀), ..., exp(L_d v_{d - 1}))` and `B₀ = U_d A₀ U_dᵀ` with `v₀ > -v_{d - 1}`.
Birkhoff Hilbert-metric contraction on four disjoint unit-sphere caps locates a critical pair
`(δ_*, u_*)` with `u_* < 0` minimizing the leading eigenvalue in `u` at value `1`, Schur spectral
perturbation and half-period Fourier inversion give a `c / √k` even-slice lower bound forcing
divergence on `N = Γ ∩ SL(d, ℝ)` at `δ_*`, and Lie-Trotter root extraction with `t_* = u_*/δ_* ≠ 0`
proves Zariski density of `Γ` in `GL(d, ℝ)`. We also prove the affirmative answer for `d ≤ 1`,
finiteness of Frobenius balls and discreteness for `d ≥ 1`, Zariski-closure invariance for
subsemigroups and normal subgroups, and the `d = 2` inversion-symmetry obstruction.

AMS 2020 Mathematics Subject Classification: 20, 22, 37.
-/

@[expose] public section

namespace Mathoverflow393324

/-- The Frobenius norm `√(∑_{i, j} g_{i, j}²)` of an invertible real `d × d` matrix `g`. -/
noncomputable def frobNorm {d : ℕ} (g : Matrix.GeneralLinearGroup (Fin d) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ((g : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2)

/-- The Frobenius-norm Poincare series `∑_{x ∈ S} ‖x‖_F^{-s}` in `[0, ∞]`. -/
noncomputable def poincareSeries {d : ℕ}
    (S : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) (s : ℝ) : ENNReal :=
  ∑' x : S, ENNReal.ofReal (frobNorm (x : Matrix.GeneralLinearGroup (Fin d) ℝ) ^ (-s))

/-- The set of real exponents `s` at which `poincareSeries S s` is finite. -/
def convergenceSet {d : ℕ} (S : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) : Set ℝ :=
  {s | poincareSeries S s < ⊤}

/-- The abscissa of convergence `inf (convergenceSet S)` of `poincareSeries S`. -/
noncomputable def convergenceAbscissa {d : ℕ}
    (S : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) : ℝ :=
  sInf (convergenceSet S)

/-- A subset `S ⊆ GL(d, ℝ)` is Zariski dense in `GL(d, ℝ)` if every polynomial in the `d²`
matrix entries vanishing on `S` vanishes on all of `GL(d, ℝ)`. -/
def IsZariskiDense {d : ℕ} (S : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) : Prop :=
  ∀ p : MvPolynomial (Fin d × Fin d) ℝ,
    (∀ g ∈ S, MvPolynomial.eval
      (fun ij : Fin d × Fin d => (g : Matrix (Fin d) (Fin d) ℝ) ij.1 ij.2) p = 0) →
    ∀ g : Matrix.GeneralLinearGroup (Fin d) ℝ, MvPolynomial.eval
      (fun ij : Fin d × Fin d => (g : Matrix (Fin d) (Fin d) ℝ) ij.1 ij.2) p = 0
private abbrev GLd (d : ℕ) := Matrix.GeneralLinearGroup (Fin d) ℝ
private abbrev Matd (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev MPol (d : ℕ) := MvPolynomial (Fin d × Fin d) ℝ
private noncomputable abbrev mexp {d : ℕ} (X : Matd d) : Matd d := NormedSpace.exp X
open Real (add_one_le_exp exp exp_add exp_log exp_mul exp_nat_mul exp_neg exp_pos exp_zero log
  log_div log_exp log_le_log log_one log_pos mul_rpow norm_of_nonneg one_le_exp pi pi_pos
  rpow_le_rpow rpow_mul rpow_natCast rpow_neg rpow_one rpow_pos_of_pos sInf_nonneg sq_sqrt sqrt
  sqrt_le_sqrt sqrt_lt_sqrt sqrt_one sqrt_sq)
open Complex (I I_im I_re abs_im_le_norm abs_re_le_norm exp_ofReal_mul_I im_sum norm_I
  norm_exp_ofReal_mul_I norm_real ofReal_add ofReal_exp ofReal_im ofReal_intCast ofReal_inv
  ofReal_mul ofReal_pow ofReal_re ofReal_sub re_sum)
open Finset (card_univ mem_univ mul_sum range single_le_sum sum_add_distrib sum_congr sum_const
  sum_eq_zero sum_le_sum sum_mul sum_nonneg sum_range_one sum_range_succ sum_sub_distrib)
open Matrix (det_diagonal det_mul det_one diagonal diagonal_apply_ne diagonal_mul_diagonal
  mulVec_add mulVec_mulVec mulVec_smul one_apply one_apply_ne single_apply transpose_apply
  transvection)
open MvPolynomial (aeval aeval_X aeval_def eval_C eval_X eval₂_C ringHom_ext)
open Polynomial (coe_evalRingHom evalRingHom eval_add eval_mul eval_zero)
open Filter (Tendsto atTop)
open Function (Injective Surjective iterate_add_apply iterate_succ_apply' iterate_zero_apply
  update_of_ne update_self)
open ENNReal (ofReal ofReal_le_ofReal ofReal_sum_of_nonneg sum_le_tsum toReal_mono toReal_ofReal
  tsum_le_tsum tsum_sigma')
open intervalIntegral (integral_add_adjacent_intervals integral_const integral_const_mul
  integral_eq_sub_of_hasDerivAt integral_mono_on integral_neg integral_sub)
open MeasureTheory (volume)
open Metric (tendsto_atTop)
open Subgroup (subset_closure)
open NormedSpace (exp_eq_tsum)

private noncomputable def q8 {d : ℕ} (M : Matd d) : ℝ := ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2

private noncomputable def ze {d : ℕ} (M : Matd d) : ℝ := sqrt (q8 M)

private theorem pa0 {d : ℕ} (g : GLd d) :
    frobNorm g = ze (g : Matd d) := rfl

private theorem Wf {d : ℕ} (M : Matd d) :
    0 ≤ q8 M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

private theorem pa9 {d : ℕ} (M : Matd d) :
    0 ≤ ze M :=
  Real.sqrt_nonneg _

private theorem Wv {d : ℕ} (M : Matd d) (i j : Fin d) :
    |M i j| ≤ ze M := by
  rw [← Real.sqrt_sq_eq_abs]; apply sqrt_le_sqrt
  have h1 : (M i j) ^ 2 ≤ ∑ l : Fin d, (M i l) ^ 2 :=
    single_le_sum (fun l _ => sq_nonneg (M i l)) (mem_univ j)
  exact h1.trans (single_le_sum (fun k _ => sum_nonneg fun l _ => sq_nonneg (M k l)) (mem_univ i))

private theorem Wn {d : ℕ} {M : Matd d} (hM : M ≠ 0) :
    0 < ze M := by
  have ⟨i, j, hij⟩ : ∃ i j : Fin d, M i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hM (Matrix.ext fun i j => h i j)
  exact lt_of_lt_of_le (abs_pos.mpr hij) (Wv M i j)

private theorem wm {d : ℕ} (hd : 1 ≤ d) (g : GLd d) :
    0 < frobNorm g := by
  apply Wn; intro h0
  have h1 : (g * g⁻¹).val = (0 : Matd d) := by rw [Units.val_mul, h0, zero_mul]
  rw [mul_inv_cancel, Units.val_one] at h1; let i0 : Fin d := ⟨0, by omega⟩
  have : (1 : Matd d) i0 i0 = 0 := by rw [h1]; rfl
  simp at this

private theorem Zp {d : ℕ} (A B : Matd d) :
    ze (A * B) ≤ ze A * ze B := by
  unfold ze; rw [← Real.sqrt_mul (Wf A)]; apply sqrt_le_sqrt
  have J4 : ∀ i j : Fin d, ((A * B) i j) ^ 2 ≤
      (∑ k : Fin d, (A i k) ^ 2) * (∑ k : Fin d, (B k j) ^ 2) := fun i j => by
    simpa [Matrix.mul_apply] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) (fun k => A i k)
        (fun k => B k j)
  calc q8 (A * B)
      ≤ ∑ i : Fin d, ∑ j : Fin d, (∑ k : Fin d, (A i k) ^ 2) * (∑ k : Fin d, (B k j) ^ 2) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => J4 i j
    _ = ∑ i : Fin d, (∑ k : Fin d, (A i k) ^ 2) * (∑ j : Fin d, ∑ k : Fin d, (B k j) ^ 2) := by
        refine sum_congr rfl fun i _ => ?_
        rw [← mul_sum]
    _ = (∑ i : Fin d, ∑ k : Fin d, (A i k) ^ 2) * (∑ k : Fin d, ∑ j : Fin d, (B k j) ^ 2) := by
        rw [← sum_mul, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun j k => (B k j) ^ 2)]
    _ = q8 A * q8 B := rfl

private theorem Z7 {d : ℕ} :
    ze (1 : Matd d) = sqrt (d : ℝ) := by
  unfold ze q8; congr 1; simp [one_apply]

private theorem Wg {d : ℕ} (hd : 1 ≤ d) (g : GLd d) :
    1 ≤ max (frobNorm g) (frobNorm g⁻¹) := by
  by_contra h
  push Not at h
  have h1 : sqrt (d : ℝ) ≤ frobNorm g * frobNorm g⁻¹ := by
    calc sqrt (d : ℝ)
        = ze (1 : Matd d) := Z7.symm
      _ = ze (g.val * (g⁻¹).val) := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      _ ≤ frobNorm g * frobNorm g⁻¹ := Zp g.val (g⁻¹).val
  have J5 : frobNorm g * frobNorm g⁻¹ < 1 := by
    have ha := lt_of_le_of_lt (le_max_left _ _) h; have hb := lt_of_le_of_lt (le_max_right _ _) h
    nlinarith [wm hd g, wm hd g⁻¹]
  have hd1 : (1 : ℝ) ≤ sqrt (d : ℝ) := by rw [← sqrt_one]; exact sqrt_le_sqrt (by exact_mod_cast hd)
  linarith

private noncomputable def Qw (d : ℕ) (c : ℝ) (hc : c ≠ 0) :
    GLd d :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (c • (1 : Matd d)) (by
    rw [Matrix.det_smul, Fintype.card_fin, det_one, mul_one]
    exact pow_ne_zero d hc)

private theorem Qx {d : ℕ} (hd : 1 ≤ d)
    {S : Set (GLd d)} (hS : IsZariskiDense S) :
    S.Infinite := by
  intro hfin; let i0 : Fin d := ⟨0, by omega⟩
  let p : MPol d := ∏ g ∈ hfin.toFinset, (MvPolynomial.X (i0, i0) - MvPolynomial.C (g.val i0 i0))
  have jg5 : ∀ g ∈ S, MvPolynomial.eval
      (fun ij : Fin d × Fin d => (g : Matd d) ij.1 ij.2) p = 0 := by
    intro g hg; simp only [p, map_prod, map_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (hfin.mem_toFinset.mpr hg) (sub_self _)
  let vals : Finset ℝ := hfin.toFinset.image (fun g : GLd d => g.val i0 i0)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ((m + 1 : ℕ) : ℝ) ∉ vals := by
    by_contra Jl
    push Not at Jl
    have hinj : Injective (fun m : ℕ => (⟨((m + 1 : ℕ) : ℝ), Jl m⟩ : vals)) := by
      intro a b hab; have : ((a + 1 : ℕ) : ℝ) = ((b + 1 : ℕ) : ℝ) := congrArg Subtype.val hab
      exact Nat.succ.inj (Nat.cast_injective this)
    have : Finite ℕ := Finite.of_injective _ hinj; exact not_finite ℕ
  have hc : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hev := hS p jg5 (Qw d ((m + 1 : ℕ) : ℝ) hc)
  simp only [p, map_prod, map_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, sub_eq_zero] at hev
  obtain ⟨g, hg, heq⟩ := hev
  have hsc : (Qw d ((m + 1 : ℕ) : ℝ) hc).val i0 i0 = ((m + 1 : ℕ) : ℝ) := by simp [Qw]
  rw [hsc] at heq; exact hm (Finset.mem_image.mpr ⟨g, hg, heq.symm⟩)

private theorem zr {d : ℕ} (hd : 1 ≤ d) (Γ : Subgroup (GLd d))
    (hZ : IsZariskiDense (Γ : Set (GLd d)))
    {s : ℝ} (hs : s ∈ convergenceSet (Γ : Set (GLd d))) :
    0 < s := by
  by_contra hle
  push Not at hle
  let A : Set (GLd d) := {g ∈ (Γ : Set (GLd d)) | 1 ≤ frobNorm g}
  have jm8 : A.Infinite := by
    intro hAfin
    have jq : (Γ : Set (GLd d)) ⊆ A ∪ (fun g => g⁻¹) '' A := by
      intro g hg; have hm := Wg hd g
      rcases le_total (frobNorm g) (frobNorm g⁻¹) with h1 | h1
      · rw [max_eq_right h1] at hm
        exact Or.inr ⟨g⁻¹, ⟨Γ.inv_mem hg, hm⟩, inv_inv g⟩
      · rw [max_eq_left h1] at hm
        exact Or.inl ⟨hg, hm⟩
    exact Qx hd hZ ((hAfin.union (hAfin.image _)).subset jq)
  let C : ℝ := (poincareSeries (Γ : Set (GLd d)) s).toReal; obtain ⟨n, hn⟩ := exists_nat_gt C
  obtain ⟨F, hFA, Kc⟩ := jm8.exists_subset_card_eq n
  let F' : Finset (Γ : Set (GLd d)) :=
    F.attach.map ⟨fun x => ⟨x.1, (hFA x.2).1⟩, fun _ _ h => Subtype.ext (by injection h)⟩
  have ji1 : (n : ENNReal) ≤ poincareSeries (Γ : Set (GLd d)) s := by
    calc (n : ENNReal)
        = ∑ _x ∈ F', (1 : ENNReal) := by simp [F', Kc]
      _ ≤ ∑ x ∈ F', ofReal (frobNorm x.1 ^ (-s)) := by
          refine sum_le_sum fun x hx => ?_
          rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
          exact ENNReal.one_le_ofReal.mpr (Real.one_le_rpow (hFA y.2).2 (by linarith))
      _ ≤ poincareSeries (Γ : Set (GLd d)) s := sum_le_tsum F'
  have jeu : (n : ℝ) ≤ C := by simpa [C] using toReal_mono (ne_of_lt hs) ji1
  linarith

/-- Every Frobenius-norm ball in a Zariski-dense subgroup `Γ ≤ GL(d, ℝ)` (`d ≥ 1`) with nonempty
convergence set is finite. -/
theorem finite_frobNorm_ball {d : ℕ} (hd : 1 ≤ d)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin d) ℝ))
    (hZ : IsZariskiDense (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)))
    (hconv : (convergenceSet (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))).Nonempty)
    (R : ℝ) :
    {g ∈ (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) | frobNorm g ≤ R}.Finite := by
  obtain ⟨s, hs⟩ := hconv
  have ji : 0 < s := zr hd Γ hZ hs; by_cases hR : R ≤ 0
  · refine Set.finite_empty.subset fun g hg => ?_
    linarith [wm hd g, hg.2]
  push Not at hR
  by_contra hinf
  have jp : 0 < R ^ (-s) := rpow_pos_of_pos hR (-s)
  obtain ⟨n, hn⟩ := exists_nat_gt ((poincareSeries (Γ : Set (GLd d)) s).toReal / R ^ (-s))
  obtain ⟨F, hF, Kc⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq n
  let F' : Finset (Γ : Set (GLd d)) :=
    F.attach.map ⟨fun x => ⟨x.1, (hF x.2).1⟩, fun _ _ h => Subtype.ext (by injection h)⟩
  have Kq : (n : ENNReal) * ofReal (R ^ (-s)) ≤ poincareSeries (Γ : Set (GLd d)) s := by
    calc (n : ENNReal) * ofReal (R ^ (-s))
        = ∑ _x ∈ F', ofReal (R ^ (-s)) := by simp [F', Kc]
      _ ≤ ∑ x ∈ F', ofReal (frobNorm x.1 ^ (-s)) := by
          refine sum_le_sum fun x hx => ?_
          rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩; apply ofReal_le_ofReal
          change R ^ (-s) ≤ frobNorm y.1 ^ (-s)
          rw [rpow_neg (le_of_lt (wm hd y.1)), rpow_neg (le_of_lt hR)]
          exact inv_anti₀ (rpow_pos_of_pos (wm hd y.1) s)
            (rpow_le_rpow (le_of_lt (wm hd y.1)) (hF y.2).2 (le_of_lt ji))
      _ ≤ poincareSeries (Γ : Set (GLd d)) s := sum_le_tsum F'
  have jeu : (n : ℝ) * R ^ (-s) ≤ (poincareSeries (Γ : Set (GLd d)) s).toReal := by
    have h1 := toReal_mono (ne_of_lt hs) Kq
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, toReal_ofReal (le_of_lt jp)] at h1
  have := (div_lt_iff₀ jp).mp hn; linarith

/-- Any Zariski-dense subgroup `Γ ≤ GL(d, ℝ)` (`d ≥ 1`) with nonempty convergence set has
nonnegative abscissa of convergence. -/
theorem convergenceAbscissa_nonneg {d : ℕ} (hd : 1 ≤ d)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin d) ℝ))
    (hZ : IsZariskiDense (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))) :
    0 ≤ convergenceAbscissa (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) :=
  sInf_nonneg fun _ hs => le_of_lt (zr hd Γ hZ hs)

/-- Any Zariski-dense subgroup `Γ ≤ GL(d, ℝ)` (`d ≥ 1`) with nonempty convergence set is
discrete in the subspace topology inherited from `GL(d, ℝ)`. -/
theorem discreteTopology_of_isZariskiDense {d : ℕ} (hd : 1 ≤ d)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin d) ℝ))
    (hZ : IsZariskiDense (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)))
    (hconv : (convergenceSet (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))).Nonempty) :
    DiscreteTopology Γ := by
  have jdy : Continuous (fun g : GLd d => (g : Matd d)) := Units.continuous_val
  have jfp : Continuous (fun g : GLd d => frobNorm g) := by
    unfold frobNorm
    refine Continuous.sqrt (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_)
    exact (((continuous_apply j).comp (continuous_apply i)).comp jdy).pow 2
  rw [discreteTopology_iff_isOpen_singleton]; intro ⟨g, hg⟩; let R : ℝ := frobNorm g + 1
  let B := {x ∈ (Γ : Set (GLd d)) | frobNorm x ≤ R}
  have jgc : B.Finite := finite_frobNorm_ball hd Γ hZ hconv R
  let U : Set Γ := (fun x : Γ => frobNorm x.1) ⁻¹' Set.Iio R
  have jjy : IsOpen U := isOpen_Iio.preimage (jfp.comp continuous_subtype_val)
  let F : Set Γ := {x : Γ | x.1 ∈ B ∧ x ≠ ⟨g, hg⟩}
  have jmk : F.Finite := (jgc.preimage Subtype.val_injective.injOn).subset fun _ hx => hx.1
  have heq : ({⟨g, hg⟩} : Set Γ) = U \ F := by
    ext x; constructor
    · rintro rfl
      exact ⟨by change frobNorm g < frobNorm g + 1; linarith, fun h => h.2 rfl⟩
    · rintro ⟨hlt, hnot⟩
      by_contra hne
      exact hnot ⟨⟨x.2, le_of_lt hlt⟩, hne⟩
  rw [heq]; exact jjy.sdiff jmk.isClosed

/-- In dimensions `d ≤ 1`, Zestylemonzi's implication holds unconditionally: for `d = 0` every
divergent subsemigroup is all of `GL(0, ℝ)`, and for `d = 1` no Zariski-dense subgroup has
nonempty convergence set. -/
theorem mathoverflow_393324_of_le_one {d : ℕ} (hd : d ≤ 1)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin d) ℝ))
    (N : Subsemigroup (Matrix.GeneralLinearGroup (Fin d) ℝ))
    (hZ : IsZariskiDense (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)))
    (hconv : (convergenceSet (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))).Nonempty)
    (hNdiv : poincareSeries (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))
      (convergenceAbscissa (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))) = ⊤) :
    IsZariskiDense (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · have hne : (N : Set (GLd 0)).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 : poincareSeries (N : Set (GLd 0)) (convergenceAbscissa (Γ : Set (GLd 0))) = 0 := by
        rw [poincareSeries, hempty]; simp
      exact ENNReal.zero_ne_top (h0.symm.trans hNdiv)
    obtain ⟨g0, hg0⟩ := hne
    intro p hp g; have jq : g = g0 := Units.ext (Matrix.ext fun i => Fin.elim0 i)
    rw [jq]; exact hp g0 hg0
  · exfalso
    have jgc := finite_frobNorm_ball (le_refl 1) Γ hZ hconv 1
    let i0 : Fin 1 := ⟨0, Nat.zero_lt_one⟩
    have jo2 : ∀ g ∈ (Γ : Set (GLd 1)), |g.val i0 i0| = 1 := by
      intro g hg
      have hfn : ∀ x : GLd 1, frobNorm x = |x.val i0 i0| := fun x => by
        simp [frobNorm, Real.sqrt_sq_eq_abs, i0]
      have k7 : ∀ (x : GLd 1) (k : ℕ), (x ^ k).val i0 i0 = (x.val i0 i0) ^ k := by
        intro x k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one]
          change (x ^ k).val i0 i0 * x.val i0 i0 = (x.val i0 i0) ^ (k + 1); rw [ih, pow_succ]
      have jfx : ∀ x ∈ (Γ : Set (GLd 1)), ¬ |x.val i0 i0| < 1 := by
        intro x hx hlt
        have hx0 : 0 < |x.val i0 i0| := by rw [← hfn x]; exact wm (le_refl 1) x
        have hinj : Injective (fun k : ℕ => x ^ k) := by
          intro a b hab; have hab' : x ^ a = x ^ b := hab
          have h1 : |(x ^ a).val i0 i0| = |(x ^ b).val i0 i0| := by rw [hab']
          rw [k7, k7, abs_pow, abs_pow] at h1
          exact StrictAnti.injective (fun m n hmn => pow_lt_pow_right_of_lt_one₀ hx0 hlt hmn) h1
        have jks : Set.range (fun k : ℕ => x ^ k) ⊆ {y ∈ (Γ : Set (GLd 1)) | frobNorm y ≤ 1} := by
          rintro _ ⟨k, rfl⟩; refine ⟨Γ.pow_mem hx k, ?_⟩
          rw [hfn, k7, abs_pow]; exact pow_le_one₀ (le_of_lt hx0) (le_of_lt hlt)
        exact (Set.infinite_range_of_injective hinj) (jgc.subset jks)
      rcases lt_trichotomy |g.val i0 i0| 1 with hlt | heq | hgt
      · exact False.elim (jfx g hg hlt)
      · exact heq
      · exfalso
        apply jfx g⁻¹ (Γ.inv_mem hg)
        have kr : g.val i0 i0 * (g⁻¹).val i0 i0 = 1 := by
          have h1 : (g * g⁻¹).val i0 i0 = 1 := by rw [mul_inv_cancel]; rfl
          rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one] at h1; exact h1
        have kw : |(g⁻¹).val i0 i0| = |g.val i0 i0|⁻¹ := by
          have := congrArg abs kr; rw [abs_mul, abs_one] at this
          exact eq_inv_of_mul_eq_one_right this
        rw [kw]; exact inv_lt_one_of_one_lt₀ hgt
    let p : MPol 1 := MvPolynomial.X (i0, i0) ^ 2 - 1
    have jg5 : ∀ g ∈ (Γ : Set (GLd 1)),
        MvPolynomial.eval (fun ij => (g : Matd 1) ij.1 ij.2) p = 0 := by
      intro g hg
      have hsq : (g.val i0 i0) ^ 2 = 1 := by rw [← sq_abs, jo2 g hg, one_pow]
      simp [p, hsq]
    have h2 := hZ p jg5 (Qw 1 2 (by norm_num)); simp [p, Qw] at h2; norm_num at h2

private noncomputable def p8 {d : ℕ} (g : GLd d) :
    MPol d →ₐ[ℝ] MPol d :=
  aeval fun ij : Fin d × Fin d =>
    ∑ k : Fin d, MvPolynomial.C (g.val ij.1 k) * MvPolynomial.X (k, ij.2)

private theorem zk {d : ℕ} (g x : GLd d) (p : MPol d) :
    MvPolynomial.eval (fun ij => x.val ij.1 ij.2) (p8 g p) =
      MvPolynomial.eval (fun ij => (g * x).val ij.1 ij.2) p := by
  have h : (aeval fun ij : Fin d × Fin d => x.val ij.1 ij.2).comp (p8 g) =
      (aeval fun ij : Fin d × Fin d => (g * x).val ij.1 ij.2) := by
    apply MvPolynomial.algHom_ext; intro ij; simp [p8, Units.val_mul, Matrix.mul_apply]
  exact AlgHom.congr_fun h p

private theorem z2 {d : ℕ} (g h : GLd d) (p : MPol d) :
    p8 h (p8 g p) = p8 (g * h) p := by
  have heq : (p8 h).comp (p8 g) = p8 (g * h) := by
    apply MvPolynomial.algHom_ext; intro ij
    simp only [AlgHom.coe_comp, Function.comp_apply, p8, aeval_X,
      map_sum, map_mul, MvPolynomial.aeval_C, mul_sum, Units.val_mul, Matrix.mul_apply]
    rw [Finset.sum_comm]; refine sum_congr rfl fun l _ => ?_
    rw [sum_mul]; refine sum_congr rfl fun k _ => ?_
    rw [MvPolynomial.algebraMap_eq, ← mul_assoc, ← MvPolynomial.C_mul]
  exact AlgHom.congr_fun heq p

private theorem Q4 {d : ℕ} (p : MPol d) :
    p8 (1 : GLd d) p = p := by
  have heq : p8 (1 : GLd d) = AlgHom.id ℝ _ := by
    apply MvPolynomial.algHom_ext; intro ij; simp [p8, one_apply]
  exact AlgHom.congr_fun heq p

/-- A nonempty subsemigroup `N` of `GL(d, ℝ)` is Zariski dense if and only if the subgroup
generated by `N` is Zariski dense, proved via the Noetherian ascending chain of vanishing ideals
in the polynomial coordinate ring. -/
theorem isZariskiDense_iff_subgroup_closure {d : ℕ}
    (N : Subsemigroup (Matrix.GeneralLinearGroup (Fin d) ℝ))
    (hN : (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)).Nonempty) :
    IsZariskiDense (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) ↔
      IsZariskiDense (Subgroup.closure (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) :
        Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) := by
  constructor
  · intro h p hp
    exact h p fun g hg => hp g (subset_closure hg)
  · intro h p hp
    let ev : GLd d → MPol d →+* ℝ := fun g => MvPolynomial.eval (fun ij => (g : Matd d) ij.1 ij.2)
    let M : Set (GLd d) := {g | ∀ q : MPol d, (∀ n ∈ N, ev n q = 0) → ev g q = 0}
    have hNM : (N : Set (GLd d)) ⊆ M := fun n hn _ hq => hq n hn
    have kr : ∀ {g₁ g₂}, g₁ ∈ M → g₂ ∈ M → g₁ * g₂ ∈ M := by
      intro g₁ g₂ hg₁ hg₂ q hq
      have jo : ∀ n₁ ∈ N, ev g₂ (p8 n₁ q) = 0 := fun n₁ hn₁ =>
        hg₂ _ fun n₂ hn2 => (zk n₁ n₂ q).trans (hq _ (N.mul_mem hn₁ hn2))
      let rightMul : MPol d →ₐ[ℝ] MPol d := aeval fun ij : Fin d × Fin d =>
          ∑ k : Fin d, MvPolynomial.X (ij.1, k) * MvPolynomial.C ((g₂ : Matd d) k ij.2)
      have jfn : ∀ x : GLd d, ev x (rightMul q) = ev (x * g₂) q := fun x => by
        have hR : (aeval fun ij : Fin d × Fin d => x.val ij.1 ij.2).comp
            rightMul =
            (aeval fun ij : Fin d × Fin d => (x * g₂).val ij.1 ij.2) := by
          apply MvPolynomial.algHom_ext; intro ij; simp [rightMul, Units.val_mul, Matrix.mul_apply]
        exact AlgHom.congr_fun hR q
      rw [← jfn g₁]; exact hg₁ _ fun n₁ hn₁ => (jfn n₁).trans ((zk n₁ g₂ q).symm.trans (jo n₁ hn₁))
    let Iz : Ideal (MPol d) :=
      { carrier := {q | ∀ x ∈ M, ev x q = 0}
        add_mem' := fun ha hb x hx => by rw [map_add, ha x hx, hb x hx, add_zero]
        zero_mem' := fun x _ => map_zero (ev x)
        smul_mem' := fun r {a} ha x hx => by
          change ev x (r * a) = 0; rw [map_mul, ha x hx, mul_zero] }
    have Jm : ∀ g ∈ M, ∀ q ∈ Iz, p8 g⁻¹ q ∈ Iz := by
      intro g hg
      have jjz : ∀ m : ℕ, 1 ≤ m → g ^ m ∈ M := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          rcases eq_or_ne m 0 with rfl | hm0
          · simpa using hg
          · rw [pow_succ]; exact kr (ih (by omega)) hg
      have jmr : ∀ {a b : ℕ}, a ≤ b → ∀ {r : MPol d}, p8 (g ^ a) r ∈ Iz → p8 (g ^ b) r ∈ Iz := by
        intro a b hab r hr; obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
        rcases eq_or_ne c 0 with rfl | hc0
        · simpa using hr
        · rw [pow_add, ← z2]
          intro x hx; exact (zk (g ^ c) x _).trans (hr _ (kr (jjz c (Nat.pos_of_ne_zero hc0)) hx))
      let J : ℕ →o Ideal (MPol d) :=
        { toFun := fun k => Iz.comap (p8 (g ^ k)).toRingHom,
          monotone' := fun _ _ hab _ hr => jmr hab hr }
      obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance J
      have jlr : ∀ r : MPol d, p8 (g ^ (k + 1)) r ∈ Iz → p8 (g ^ k) r ∈ Iz := by
        intro r hr; have jn7 : r ∈ J (k + 1) := hr
        rw [← hk (k + 1) (Nat.le_succ k)] at jn7; exact jn7
      have jgk : ∀ r : MPol d, p8 g r ∈ Iz → r ∈ Iz := by
        intro r hr
        have jn5 : ∀ m : ℕ, m ≤ k → ∀ s : MPol d,
            p8 (g ^ (k - m + 1)) s ∈ Iz → p8 (g ^ (k - m)) s ∈ Iz := by
          intro m hm
          induction m with
          | zero => intro s hs; simpa using jlr s hs
          | succ m ihm =>
            intro s hs; have jq : k - m = (k - (m + 1)) + 1 := by omega
            have jnj : p8 (g ^ (k - m + 1)) (p8 g⁻¹ s) ∈ Iz := by
              rw [z2, jq, pow_succ', ← mul_assoc, inv_mul_cancel, one_mul]; exact hs
            have hgot := ihm (by omega) (p8 g⁻¹ s) jnj
            rwa [z2, jq, pow_succ', ← mul_assoc, inv_mul_cancel, one_mul] at hgot
        have h0 := jn5 k (le_refl k) r (by simpa [Nat.sub_self, pow_one] using hr)
        simpa [Nat.sub_self, pow_zero, Q4] using h0
      intro q hq; apply jgk; rw [z2, inv_mul_cancel, Q4]; exact hq
    obtain ⟨n0, hn0⟩ := hN
    have hg0 : n0 ∈ M := hNM hn0
    have jhe : (1 : GLd d) ∈ M := by
      intro q hq; have hqI : q ∈ Iz := fun x hx => hx q hq
      have := Jm n0 hg0 q hqI n0 hg0; rwa [zk, inv_mul_cancel] at this
    let Mgrp : Subgroup (GLd d) :=
      { carrier := M
        one_mem' := jhe
        mul_mem' := kr
        inv_mem' := fun {g} hg q hq => by
          have hqI : q ∈ Iz := fun x hx => hx q hq
          have := Jm g hg q hqI 1 jhe
          rwa [zk, mul_one] at this }
    have hcl : Subgroup.closure (N : Set (GLd d)) ≤ Mgrp := (Subgroup.closure_le Mgrp).mpr hNM
    exact h p fun g hg => hcl hg p hp

/-- The Zariski closure of any normal subgroup `N` of a Zariski-dense subgroup `Γ ≤ GL(d, ℝ)` is
normal in all of `GL(d, ℝ)`: every polynomial vanishing on `N` vanishes on `g n g⁻¹` for all
`g ∈ GL(d, ℝ)` and `n ∈ N`. -/
theorem normal_zariskiClosure_conj_invariant {d : ℕ}
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin d) ℝ))
    (N : Subgroup (Matrix.GeneralLinearGroup (Fin d) ℝ))
    (hZ : IsZariskiDense (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)))
    (hNsub : N ≤ Γ)
    (hNnorm : ∀ γ ∈ Γ, ∀ n ∈ N, γ * n * γ⁻¹ ∈ N)
    (p : MvPolynomial (Fin d × Fin d) ℝ)
    (hp : ∀ n ∈ N, MvPolynomial.eval
      (fun ij => (n : Matrix (Fin d) (Fin d) ℝ) ij.1 ij.2) p = 0)
    (g : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (n : Matrix.GeneralLinearGroup (Fin d) ℝ) (hn : n ∈ N) :
    MvPolynomial.eval (fun ij =>
      ((g * n * g⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ) ij.1 ij.2) p = 0 := by
  let Xmat : Matrix (Fin d) (Fin d) (MPol d) := Matrix.of fun i j => MvPolynomial.X (i, j)
  let adjX := Xmat.adjugate; let detX := Xmat.det
  let nMat : Matrix (Fin d) (Fin d) (MPol d) :=
    Matrix.of fun i j => MvPolynomial.C ((n : Matd d) i j)
  let Mpoly := Xmat * nMat * adjX; let _ := hNsub
  let r : MPol d := ∑ m ∈ p.support, MvPolynomial.C (MvPolynomial.coeff m p) *
      detX ^ (p.totalDegree - m.sum fun _ e => e) *
      ∏ v ∈ m.support, (Mpoly v.1 v.2) ^ m v
  have hev : ∀ x : GLd d, MvPolynomial.eval (fun ij => x.val ij.1 ij.2) r =
      x.val.det ^ p.totalDegree *
      MvPolynomial.eval (fun ij => (x * n * x⁻¹).val ij.1 ij.2) p := by
    intro x; let φ := MvPolynomial.eval (fun ij : Fin d × Fin d => x.val ij.1 ij.2)
    have jfk : φ.mapMatrix Xmat = x.val := by ext a b; simp [Xmat, φ]
    have jmn : φ.mapMatrix nMat = n.val := by ext a b; simp [nMat, φ]
    have hdet : φ detX = x.val.det := by rw [show detX = Xmat.det from rfl, RingHom.map_det, jfk]
    have jkh : φ.mapMatrix adjX = x.val.adjugate := by
      rw [show adjX = Xmat.adjugate from rfl, RingHom.map_adjugate, jfk]
    have hM : ∀ i j : Fin d, φ (Mpoly i j) = x.val.det * (x * n * x⁻¹).val i j := by
      intro i j
      have jar : φ.mapMatrix Mpoly = x.val * n.val * x.val.adjugate := by
        simp only [Mpoly, map_mul, jfk, jmn, jkh]
      have jef : x.val.adjugate = x.val.det • (x⁻¹).val := by
        calc x.val.adjugate
            = (x⁻¹).val * (x.val * x.val.adjugate) := by
              rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          _ = x.val.det • (x⁻¹).val := by rw [Matrix.mul_adjugate, Matrix.mul_smul, mul_one]
      have jg3 := congrArg (fun A : Matd d => A i j) jar
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, jef, Matrix.mul_smul,
        Matrix.smul_apply, smul_eq_mul] at jg3
      exact jg3
    change φ r = _; dsimp only [r]; rw [map_sum, MvPolynomial.eval_eq', mul_sum]
    refine sum_congr rfl fun m hm => ?_
    simp only [map_mul, map_pow, map_prod]
    have hdeg : (m.sum fun _ e => e) ≤ p.totalDegree := MvPolynomial.le_totalDegree hm
    have J5 : ∏ v ∈ m.support, φ (Mpoly v.1 v.2) ^ m v = (x : Matd d).det ^ (m.sum fun _ e => e) *
        ∏ v : Fin d × Fin d, (((x * n * x⁻¹ : GLd d) : Matd d) v.1 v.2) ^ m v := by
      simp_rw [hM, mul_pow, Finset.prod_mul_distrib]; congr 1
      · rw [Finset.prod_pow_eq_pow_sum]; rfl
      · refine Finset.prod_subset (Finset.subset_univ _) fun v _ hv => ?_
        rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
    change φ (MvPolynomial.C (MvPolynomial.coeff m p)) *
        φ detX ^ (p.totalDegree - m.sum fun _ e => e) *
        ∏ v ∈ m.support, φ (Mpoly v.1 v.2) ^ m v = _
    rw [eval_C, hdet, J5]
    have jgf : (x : Matd d).det ^ (p.totalDegree - m.sum fun _ e => e) *
        (x : Matd d).det ^ (m.sum fun _ e => e) =
        (x : Matd d).det ^ p.totalDegree := by
      rw [← pow_add, Nat.sub_add_cancel hdeg]
    calc MvPolynomial.coeff m p * (x : Matd d).det ^ (p.totalDegree - m.sum fun _ e => e) *
          ((x : Matd d).det ^ (m.sum fun _ e => e) * ∏ v : Fin d × Fin d, ((x * n * x⁻¹ : GLd d) :
                Matd d) v.1 v.2 ^ m v)
        = ((x : Matd d).det ^ (p.totalDegree - m.sum fun _ e => e) *
            (x : Matd d).det ^ (m.sum fun _ e => e)) *
          (MvPolynomial.coeff m p * ∏ v : Fin d × Fin d, ((x * n * x⁻¹ : GLd d) :
              Matd d) v.1 v.2 ^ m v) := by ring
      _ = _ := by rw [jgf]
  have jjj : ∀ γ ∈ (Γ : Set (GLd d)),
      MvPolynomial.eval (fun ij => (γ : Matd d) ij.1 ij.2) r = 0 := by
    intro γ hγ; rw [hev γ, hp _ (hNnorm γ hγ n hn), mul_zero]
  have hrg := hZ r jjj g; rw [hev g] at hrg
  have ji4 : (g : Matd d).det ≠ 0 := Matrix.isUnit_iff_isUnit_det _ |>.mp g.isUnit |>.ne_zero
  exact (mul_eq_zero.mp hrg).resolve_left (pow_ne_zero _ ji4)

/-- Exact two-dimensional inverse Frobenius-norm identity: for every `h ∈ GL(2, ℝ)`,
`‖h⁻¹‖_F = |det h|⁻¹ ‖h‖_F`; in particular `‖h⁻¹‖_F = ‖h‖_F` whenever `|det h| = 1`. -/
theorem frobNorm_inv_dim_two (h : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
    frobNorm h⁻¹ = |(h : Matrix (Fin 2) (Fin 2) ℝ).det|⁻¹ * frobNorm h := by
  let M : Matd 2 := h.val
  have hdet : M.det ≠ 0 := Matrix.isUnit_iff_isUnit_det M |>.mp h.isUnit |>.ne_zero
  have jkh : M * (M.det⁻¹ • M.adjugate) = 1 := by
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  have kw : (h⁻¹).val = M.det⁻¹ • M.adjugate := by
    calc (h⁻¹).val
        = (h⁻¹).val * (M * (M.det⁻¹ • M.adjugate)) := by rw [jkh, mul_one]
      _ = M.det⁻¹ • M.adjugate := by
          rw [← mul_assoc, show (h⁻¹).val * M = 1 from by
            rw [show M = h.val from rfl, ← Units.val_mul, inv_mul_cancel, Units.val_one], one_mul]
  have hsq : q8 (h⁻¹).val = (M.det⁻¹) ^ 2 * q8 M := by
    rw [kw]
    simp only [q8, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  change sqrt (q8 (h⁻¹).val) = |M.det|⁻¹ * sqrt (q8 M)
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_inv]

/-- The central scalar twist `exp(t) • h ∈ GL(d, ℝ)` of `h ∈ GL(d, ℝ)` for `t ∈ ℝ`. -/
noncomputable def expScaleGL {d : ℕ} (t : ℝ) (h : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Matrix.GeneralLinearGroup (Fin d) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Real.exp t • (1 : Matrix (Fin d) (Fin d) ℝ))
    (fun h0 => mul_ne_zero (pow_ne_zero (Fintype.card (Fin d)) (Real.exp_ne_zero t))
      ((Matrix.det_one (n := Fin d) (R := ℝ)).symm ▸ one_ne_zero)
      ((Matrix.det_smul (1 : Matrix (Fin d) (Fin d) ℝ) (Real.exp t)).symm.trans h0)) * h

private theorem Qs {d : ℕ} (t : ℝ) (h : GLd d) :
    frobNorm (expScaleGL t h) = exp t * frobNorm h := by
  have jj2 : (expScaleGL t h).val = exp t • h.val := by simp [expScaleGL]
  change sqrt (q8 (expScaleGL t h).val) = exp t * sqrt (q8 h.val); rw [jj2]
  have hsq : q8 (exp t • h.val) = (exp t) ^ 2 * q8 h.val := by
    simp only [q8, Matrix.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
  rw [hsq, Real.sqrt_mul (sq_nonneg _), sqrt_sq (le_of_lt (exp_pos t))]

/-- Two-dimensional unimodular norm-symmetry barrier: for any subgroup `Γ₀ ≤ GL(2, ℝ)` with
`|det h| = 1` on `Γ₀`, any homomorphism `χ : Γ₀ →* Multiplicative ℝ`, and any `t ∈ ℝ`, the
scalar-twisted image `Γ_t = {exp(t χ(h)) h : h ∈ Γ₀}` satisfies `poincareSeries Γ₀ s ≤
poincareSeries Γ_t s` for every `s > 0`, with strict pair inequality on every `h` with `t ≠ 0`
and `χ(h) ≠ 0`; hence `t = 0` globally minimizes the Poincare series and cannot be beaten by any
scalar character twist, unlike dimensions `d ≥ 3`. -/
theorem dim_two_scalar_twist_poincareSeries_le
    (Γ₀ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ))
    (hdet : ∀ h ∈ Γ₀, |(h : Matrix (Fin 2) (Fin 2) ℝ).det| = 1)
    (χ : Γ₀ →* Multiplicative ℝ) (t : ℝ)
    (hinj : Function.Injective (fun h : Γ₀ => expScaleGL (t * Multiplicative.toAdd (χ h)) h.1))
    {s : ℝ} (hs : 0 < s) :
    poincareSeries (Γ₀ : Set (Matrix.GeneralLinearGroup (Fin 2) ℝ)) s ≤
      poincareSeries (Set.range (fun h : Γ₀ =>
        expScaleGL (t * Multiplicative.toAdd (χ h)) h.1)) s := by
  let ψ : Γ₀ → ℝ := fun h => Multiplicative.toAdd (χ h)
  have hψ_inv : ∀ h : Γ₀, ψ h⁻¹ = -ψ h := fun h => by simp [ψ, map_inv, toAdd_inv]
  let f : Γ₀ → ENNReal := fun h => ofReal (frobNorm h.1 ^ (-s))
  let g : Γ₀ → ENNReal := fun h => ofReal (frobNorm (expScaleGL (t * ψ h) h.1) ^ (-s))
  have jkv : ∑' h : Γ₀, f h⁻¹ = ∑' h : Γ₀, f h := (Equiv.inv Γ₀).tsum_eq f
  have jke : ∑' h : Γ₀, g h⁻¹ = ∑' h : Γ₀, g h := (Equiv.inv Γ₀).tsum_eq g
  have jbi : ∀ h : Γ₀, f h + f h⁻¹ ≤ g h + g h⁻¹ := by
    intro h; have j4 : 0 < frobNorm h.1 := wm (by omega) h.1
    have jd2 : frobNorm h.1⁻¹ = frobNorm h.1 := by
      rw [frobNorm_inv_dim_two, hdet h.1 h.2, inv_one, one_mul]
    have jcu : 0 < frobNorm h.1 ^ (-s) := rpow_pos_of_pos j4 (-s)
    have hg1 : frobNorm (expScaleGL (t * ψ h) h.1) ^ (-s) =
        exp (-s * (t * ψ h)) * frobNorm h.1 ^ (-s) := by
      rw [Qs, mul_rpow (le_of_lt (exp_pos _)) (le_of_lt j4), ← exp_mul, mul_comm (t * ψ h) (-s)]
    have hg2 : frobNorm (expScaleGL (t * ψ h⁻¹) h.1⁻¹) ^ (-s) =
        exp (s * (t * ψ h)) * frobNorm h.1 ^ (-s) := by
      rw [Qs, jd2, hψ_inv, mul_rpow (le_of_lt (exp_pos _)) (le_of_lt j4), ← exp_mul]; congr 2; ring
    have hcosh : (2 : ℝ) ≤ exp (-s * (t * ψ h)) + exp (s * (t * ψ h)) := by
      let u := s * (t * ψ h)
      have kr : exp (-u) * exp u = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      have hsq : 0 ≤ (exp (-u) - exp u) ^ 2 := sq_nonneg _
      have heq : (exp (-u) + exp u) ^ 2 = (exp (-u) - exp u) ^ 2 + 4 * (exp (-u) * exp u) := by ring
      have j3 : 0 < exp (-u) + exp u := by positivity
      have hge4 : (4 : ℝ) ≤ (exp (-u) + exp u) ^ 2 := by linarith
      have hu2 : (2 : ℝ) ≤ exp (-u) + exp u := by nlinarith
      simpa only [u, neg_mul] using hu2
    have jfd : (h⁻¹ : Γ₀).1 = h.1⁻¹ := rfl; simp only [f, g, jfd]
    rw [jd2, hg1, show frobNorm (expScaleGL (t * ψ h⁻¹) h.1⁻¹) ^ (-s) =
      exp (s * (t * ψ h)) * frobNorm h.1 ^ (-s) from hg2,
      ← ENNReal.ofReal_add (le_of_lt jcu) (le_of_lt jcu),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ofReal_le_ofReal; nlinarith
  have h2 : (2 : ENNReal) * (∑' h : Γ₀, f h) ≤ (2 : ENNReal) * (∑' h : Γ₀, g h) := by
    calc (2 : ENNReal) * (∑' h : Γ₀, f h)
        = (∑' h : Γ₀, f h) + (∑' h : Γ₀, f h⁻¹) := by rw [jkv, two_mul]
      _ = ∑' h : Γ₀, (f h + f h⁻¹) := ENNReal.tsum_add.symm
      _ ≤ ∑' h : Γ₀, (g h + g h⁻¹) := tsum_le_tsum jbi
      _ = (∑' h : Γ₀, g h) + (∑' h : Γ₀, g h⁻¹) := ENNReal.tsum_add
      _ = (2 : ENNReal) * (∑' h : Γ₀, g h) := by rw [jke, two_mul]
  have hfg : (∑' h : Γ₀, f h) ≤ (∑' h : Γ₀, g h) :=
    (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h2
  have _ := hs
  let e : Γ₀ ≃ Set.range (fun h : Γ₀ => expScaleGL (t * ψ h) h.1) :=
    Equiv.ofBijective (fun h => ⟨expScaleGL (t * ψ h) h.1, ⟨h, rfl⟩⟩)
      ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun ⟨_, h, hy⟩ => ⟨h, Subtype.ext hy⟩⟩
  have jfb : (∑' h : Γ₀, g h) =
      poincareSeries (Set.range (fun h : Γ₀ => expScaleGL (t * ψ h) h.1)) s :=
    e.tsum_eq (fun x => ofReal (frobNorm x.1 ^ (-s)))
  exact jfb ▸ hfg

private def pj (d : ℕ) (i : Fin d) : ℤ := if i.1 = 0 then
    7 * (3 : ℤ) ^ (d - 2) + ∑ k ∈ range (d - 3), (3 : ℤ) ^ k
  else if i.1 + 2 < d then
    -((3 : ℤ) ^ (i.1 - 1))
  else if i.1 + 2 = d then
    -(3 * (3 : ℤ) ^ (d - 2))
  else
    -(4 * (3 : ℤ) ^ (d - 2))

private theorem Qo {d : ℕ} (hd : 3 ≤ d) :
    ∑ i : Fin d, pj d i = 0 := by
  let f : ℕ → ℤ := fun m => if m = 0 then 7 * (3 : ℤ) ^ (d - 2) + ∑ k ∈ range (d - 3), (3 : ℤ) ^ k
    else if m + 2 < d then -((3 : ℤ) ^ (m - 1))
    else if m + 2 = d then -(3 * (3 : ℤ) ^ (d - 2))
    else -(4 * (3 : ℤ) ^ (d - 2))
  have jx : ∑ i : Fin d, pj d i = ∑ m ∈ range d, f m := Fin.sum_univ_eq_sum_range f d; rw [jx]
  dsimp only [f]; obtain ⟨r, rfl⟩ : ∃ r, d = r + 3 := ⟨d - 3, by omega⟩
  simp only [show r + 3 - 2 = r + 1 by omega, show r + 3 - 3 = r by omega]
  rw [sum_range_succ, sum_range_succ, Finset.sum_range_succ']
  have k9 : ∑ k ∈ range r, (if k + 1 = 0 then 7 * (3 : ℤ) ^ (r + 1) + ∑ j ∈ range r, (3 : ℤ) ^ j
       else if k + 1 + 2 < r + 3 then -((3 : ℤ) ^ (k + 1 - 1))
       else if k + 1 + 2 = r + 3 then -(3 * (3 : ℤ) ^ (r + 1))
       else -(4 * (3 : ℤ) ^ (r + 1))) = -∑ k ∈ range r, (3 : ℤ) ^ k := by
    rw [← Finset.sum_neg_distrib]; refine sum_congr rfl fun k hk => ?_
    have hkr : k < r := Finset.mem_range.mp hk; have hk2 : k + 1 + 2 < r + 3 := by omega
    simp [hk2]
  rw [k9]; have h1 : ¬ (r + 1 = 0) := by omega
  have h2 : ¬ (r + 1 + 2 < r + 3) := by omega
  have h3 : r + 1 + 2 = r + 3 := by omega
  have h4 : ¬ (r + 2 = 0) := by omega
  have h5 : ¬ (r + 2 + 2 < r + 3) := by omega
  have h6 : ¬ (r + 2 + 2 = r + 3) := by omega
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]; ring

private theorem Zx (r : ℕ) :
    ∑ k ∈ range r, (3 : ℤ) ^ k < (3 : ℤ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, pow_succ]; have : (0 : ℤ) < (3 : ℤ) ^ r := by positivity
    linarith

private theorem zh {d : ℕ} (hd : 3 ≤ d) :
    pj d ⟨0, by omega⟩ = 7 * (3 : ℤ) ^ (d - 2) + ∑ k ∈ range (d - 3), (3 : ℤ) ^ k := by
  simp [pj]

private theorem zt {d : ℕ} (hd : 3 ≤ d) :
    pj d ⟨d - 1, by omega⟩ = -(4 * (3 : ℤ) ^ (d - 2)) := by
  unfold pj
  simp only
  split_ifs <;> omega

private theorem q5 {d : ℕ} (hd : 3 ≤ d) {i j : Fin d} (hij : i < j) :
    pj d j < pj d i := by
  have _ := hd; have hij' : i.1 < j.1 := hij
  have hM : (1 : ℤ) ≤ (3 : ℤ) ^ (d - 2) := one_le_pow₀ (by norm_num)
  have hS : (0 : ℤ) ≤ ∑ k ∈ range (d - 3), (3 : ℤ) ^ k := sum_nonneg fun _ _ => by positivity
  by_cases hi0 : i.1 = 0
  · have hj0 : j.1 ≠ 0 := by omega
    have hi : pj d i = 7 * (3 : ℤ) ^ (d - 2) + ∑ k ∈ range (d - 3), (3 : ℤ) ^ k := by simp [pj, hi0]
    have hj : pj d j < 0 := by
      unfold pj; rw [if_neg hj0]; split_ifs
      · have : (0 : ℤ) < (3 : ℤ) ^ (j.1 - 1) := by positivity
        linarith
      · linarith
      · linarith
    linarith
  · have hj0 : j.1 ≠ 0 := by omega
    unfold pj; rw [if_neg hi0, if_neg hj0]; by_cases hi2 : i.1 + 2 < d
    · rw [if_pos hi2]
      have jow : (3 : ℤ) ^ (i.1 - 1) ≤ (3 : ℤ) ^ (d - 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      by_cases hj2 : j.1 + 2 < d
      · rw [if_pos hj2]
        linarith [pow_lt_pow_right₀ (a := (3 : ℤ)) (by norm_num)
          (show i.1 - 1 < j.1 - 1 by omega)]
      · rw [if_neg hj2]; split_ifs <;> linarith
    · rw [if_neg hi2]
      have hi3 : i.1 + 2 = d := by omega
      have hj2 : ¬ (j.1 + 2 < d) := by omega
      have hj3 : ¬ (j.1 + 2 = d) := by omega
      rw [if_pos hi3, if_neg hj2, if_neg hj3]; linarith

private theorem Zq {d : ℕ} (hd : 3 ≤ d) (i : Fin d) (hi : i.1 ≠ 0) :
    pj d i ≤ pj d ⟨0, by omega⟩ - 3 := by
  have hM : (3 : ℤ) ≤ (3 : ℤ) ^ (d - 2) := by
    calc (3 : ℤ) = (3 : ℤ) ^ 1 := (pow_one 3).symm
      _ ≤ (3 : ℤ) ^ (d - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hS : (0 : ℤ) ≤ ∑ k ∈ range (d - 3), (3 : ℤ) ^ k := sum_nonneg fun _ _ => by positivity
  have jf5 : pj d i ≤ -1 := by
    unfold pj; split_ifs with h1 h2 h3
    · exact absurd h1 hi
    · have : (1 : ℤ) ≤ (3 : ℤ) ^ (i.1 - 1) := one_le_pow₀ (by norm_num)
      linarith
    · linarith
    · linarith
  rw [zh hd]; linarith

private theorem Zr {d : ℕ} (hd : 3 ≤ d) (i : Fin d) (hi : i.1 ≠ d - 1) :
    -(pj d i) ≤ -(pj d ⟨d - 1, by omega⟩) - 3 := by
  have hM : (3 : ℤ) ≤ (3 : ℤ) ^ (d - 2) := by
    calc (3 : ℤ) = (3 : ℤ) ^ 1 := (pow_one 3).symm
      _ ≤ (3 : ℤ) ^ (d - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hle : pj d ⟨d - 2, by omega⟩ ≤ pj d i := by
    rcases eq_or_lt_of_le (show i.1 ≤ d - 2 by omega) with heq | hlt
    · have : i = ⟨d - 2, by omega⟩ := Fin.ext heq
      rw [this]
    · exact le_of_lt (q5 hd (show i < ⟨d - 2, by omega⟩ from hlt))
  have jck : pj d ⟨d - 2, by omega⟩ = -(3 * (3 : ℤ) ^ (d - 2)) := by
    unfold pj; simp only
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have jd5 := zt hd; linarith

private theorem Ze {d : ℕ} (hd : 3 ≤ d) {i j : Fin d} (hij : i ≠ j) :
    pj d i + pj d j ≠ 0 := by
  have hM : (3 : ℤ) ≤ (3 : ℤ) ^ (d - 2) := by
    calc (3 : ℤ) = (3 : ℤ) ^ 1 := (pow_one 3).symm
      _ ≤ (3 : ℤ) ^ (d - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hS : (0 : ℤ) ≤ ∑ k ∈ range (d - 3), (3 : ℤ) ^ k := sum_nonneg fun _ _ => by positivity
  have J7 : ∀ k : Fin d, k.1 ≠ 0 → -(4 * (3 : ℤ) ^ (d - 2)) ≤ pj d k ∧ pj d k ≤ -1 := by
    intro k hk; constructor
    · by_cases hkl : k.1 = d - 1
      · have : k = ⟨d - 1, by omega⟩ := Fin.ext hkl
        rw [this, zt hd]
      · exact le_of_lt (by
          have := q5 hd (show k < ⟨d - 1, by omega⟩ by change k.1 < d - 1; omega)
          rwa [zt hd] at this)
    · unfold pj; split_ifs with h1 h2 h3
      · exact absurd h1 hk
      · have : (1 : ℤ) ≤ (3 : ℤ) ^ (k.1 - 1) := one_le_pow₀ (by norm_num)
        linarith
      · linarith
      · linarith
  by_cases hi0 : i.1 = 0
  · have hj0 : j.1 ≠ 0 := fun h => hij (Fin.ext (hi0.trans h.symm))
    have jmu : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [jmu, zh hd]; linarith [(J7 j hj0).1]
  · by_cases hj0 : j.1 = 0
    · have jnn : j = ⟨0, by omega⟩ := Fin.ext hj0
      rw [jnn, zh hd]; linarith [(J7 i hi0).1]
    · linarith [(J7 i hi0).2, (J7 j hj0).2]

private theorem Zs {d : ℕ} (hd : 3 ≤ d) {i₁ j1 i₂ j2 : Fin d} (h₁ : i₁ ≠ j1) (h₂ : i₂ ≠ j2)
    (heq : pj d i₁ - pj d j1 = pj d i₂ - pj d j2) :
    i₁ = i₂ ∧ j1 = j2 := by
  suffices je7 : ∀ {a₁ b₁ a₂ b₂ : Fin d}, a₁ < b₁ → a₂ < b₂ →
      pj d a₁ - pj d b₁ = pj d a₂ - pj d b₂ → a₁ = a₂ ∧ b₁ = b₂ by
    rcases lt_or_gt_of_ne h₁ with hlt1 | hgt1
    · rcases lt_or_gt_of_ne h₂ with Ki | hgt2
      · exact je7 hlt1 Ki heq
      · exfalso; linarith [q5 hd hlt1, q5 hd hgt2]
    · rcases lt_or_gt_of_ne h₂ with Ki | hgt2
      · exfalso; linarith [q5 hd hgt1, q5 hd Ki]
      · obtain ⟨ha, hb⟩ := je7 hgt1 hgt2 (by linarith); exact ⟨hb, ha⟩
  intro a₁ b₁ a₂ b₂ hlt1 Ki kf; let M : ℤ := (3 : ℤ) ^ (d - 2)
  have hM : (1 : ℤ) ≤ M := one_le_pow₀ (by norm_num)
  have k9 : ∀ x : Fin d, x.1 ≠ 0 → x.1 + 2 < d →
      pj d x = -((3 : ℤ) ^ (x.1 - 1)) ∧ (1 : ℤ) ≤ (3 : ℤ) ^ (x.1 - 1) ∧
        (3 : ℤ) ^ (x.1 - 1) < M := fun x hx0 hxm =>
    ⟨by unfold pj; rw [if_neg hx0, if_pos hxm],
      one_le_pow₀ (by norm_num), pow_lt_pow_right₀ (by norm_num) (by omega)⟩
  have jck : ∀ x : Fin d, x.1 + 2 = d → pj d x = -(3 * M) := fun x hx => by
    unfold pj; rw [if_neg (by omega), if_neg (by omega), if_pos hx]
  have jds : ∀ x : Fin d, x.1 + 1 = d → pj d x = -(4 * M) := fun x hx => by
    unfold pj; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have jbn : ∀ a b : Fin d, a < b → a.1 = 0 → 7 * M < pj d a - pj d b := by
    intro a b hab ha0
    have ha : pj d a = 7 * M + ∑ k ∈ range (d - 3), (3 : ℤ) ^ k := by simp [pj, ha0, M]
    have hS : (0 : ℤ) ≤ ∑ k ∈ range (d - 3), (3 : ℤ) ^ k := sum_nonneg fun _ _ => by positivity
    have hb0 : b.1 ≠ 0 := by have : a.1 < b.1 := hab; omega
    have hb : pj d b ≤ -1 := by
      unfold pj; rw [if_neg hb0]; split_ifs
      · linarith [one_le_pow₀ (a := (3 : ℤ)) (by norm_num) (n := b.1 - 1)]
      · linarith
      · linarith
    linarith
  have jd1 : ∀ a b : Fin d, a < b → a.1 ≠ 0 → pj d a - pj d b < 4 * M := by
    intro a b hab ha0; have : a.1 < b.1 := hab
    by_cases ham : a.1 + 2 < d
    · obtain ⟨ha, ha1, haM⟩ := k9 a ha0 ham
      by_cases hbm : b.1 + 2 < d
      · obtain ⟨hb, _, hbM⟩ := k9 b (by omega) hbm; linarith
      · by_cases hbe : b.1 + 2 = d
        · have hb := jck b hbe; linarith
        · have hb := jds b (by omega); linarith
    · have ha := jck a (by omega)
      have hb := jds b (by omega); linarith
  have heq_of_val : ∀ x y : Fin d, pj d x = pj d y → x = y := fun x y hxy => by
    rcases lt_trichotomy x y with h | h | h
    · exfalso; linarith [q5 hd h]
    · exact h
    · exfalso; linarith [q5 hd h]
  have h1' : a₁.1 < b₁.1 := hlt1; have h2' : a₂.1 < b₂.1 := Ki; by_cases ha10 : a₁.1 = 0
  · have jde : a₂.1 = 0 := by by_contra h; linarith [jbn a₁ b₁ hlt1 ha10, jd1 a₂ b₂ Ki h]
    have ha : a₁ = a₂ := Fin.ext (ha10.trans jde.symm); subst ha
    exact ⟨rfl, heq_of_val b₁ b₂ (by linarith)⟩
  · have jde : a₂.1 ≠ 0 := fun h => by linarith [jbn a₂ b₂ Ki h, jd1 a₁ b₁ hlt1 ha10]
    have jk : (b₁.1 + 2 < d → pj d a₁ - pj d b₁ < M) ∧ (a₁.1 + 2 = d → pj d a₁ - pj d b₁ = M) ∧
        (a₁.1 + 2 < d ∧ b₁.1 + 2 = d → 2 * M < pj d a₁ - pj d b₁ ∧ pj d a₁ - pj d b₁ < 3 * M) ∧
        (a₁.1 + 2 < d ∧ b₁.1 + 1 = d → 3 * M < pj d a₁ - pj d b₁ ∧ pj d a₁ - pj d b₁ < 4 * M) := by
      refine ⟨fun h => ?_, fun h => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · obtain ⟨ha, ha1, _⟩ := k9 a₁ ha10 (by omega)
        obtain ⟨hb, _, hbM⟩ := k9 b₁ (by omega) h; linarith
      · rw [jck a₁ h, jds b₁ (by omega)]; ring
      · obtain ⟨ha, ha1, haM⟩ := k9 a₁ ha10 h1; rw [ha, jck b₁ h2]; constructor <;> linarith
      · obtain ⟨ha, ha1, haM⟩ := k9 a₁ ha10 h1; rw [ha, jds b₁ h2]; constructor <;> linarith
    have jl : (b₂.1 + 2 < d → pj d a₂ - pj d b₂ < M) ∧ (a₂.1 + 2 = d → pj d a₂ - pj d b₂ = M) ∧
        (a₂.1 + 2 < d ∧ b₂.1 + 2 = d → 2 * M < pj d a₂ - pj d b₂ ∧ pj d a₂ - pj d b₂ < 3 * M) ∧
        (a₂.1 + 2 < d ∧ b₂.1 + 1 = d → 3 * M < pj d a₂ - pj d b₂ ∧ pj d a₂ - pj d b₂ < 4 * M) := by
      refine ⟨fun h => ?_, fun h => ?_, fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
      · obtain ⟨ha, ha1, _⟩ := k9 a₂ jde (by omega)
        obtain ⟨hb, _, hbM⟩ := k9 b₂ (by omega) h; linarith
      · rw [jck a₂ h, jds b₂ (by omega)]; ring
      · obtain ⟨ha, ha1, haM⟩ := k9 a₂ jde h1; rw [ha, jck b₂ h2]; constructor <;> linarith
      · obtain ⟨ha, ha1, haM⟩ := k9 a₂ jde h1; rw [ha, jds b₂ h2]; constructor <;> linarith
    by_cases hb1m : b₁.1 + 2 < d
    · have jcp : b₂.1 + 2 < d := by
        by_contra h
        by_cases je2 : a₂.1 + 2 = d
        · linarith [jk.1 hb1m, jl.2.1 je2]
        · by_cases jdz : b₂.1 + 2 = d
          · linarith [jk.1 hb1m, (jl.2.2.1 ⟨by omega, jdz⟩).1]
          · linarith [jk.1 hb1m, (jl.2.2.2 ⟨by omega, by omega⟩).1]
      obtain ⟨jn4, _, _⟩ := k9 a₁ ha10 (by omega)
      obtain ⟨he1b, _, _⟩ := k9 b₁ (by omega) hb1m
      obtain ⟨jnp, _, _⟩ := k9 a₂ jde (by omega)
      obtain ⟨he2b, _, _⟩ := k9 b₂ (by omega) jcp
      rw [jn4, he1b, jnp, he2b] at kf
      have jnd : ∀ {p q r s : ℕ}, p < q → r < s → q < s →
          (3 : ℤ) ^ q - (3 : ℤ) ^ p < (3 : ℤ) ^ s - (3 : ℤ) ^ r := by
        intro p q r s hpq hrs hqs
        have hq1 : (3 : ℤ) ^ q ≤ (3 : ℤ) ^ (s - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hr1 : (3 : ℤ) ^ r ≤ (3 : ℤ) ^ (s - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
        have hs1 : (3 : ℤ) ^ s = 3 * (3 : ℤ) ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, pow_succ']
        have hp1 : (1 : ℤ) ≤ (3 : ℤ) ^ p := one_le_pow₀ (by norm_num)
        have hsm1 : (1 : ℤ) ≤ (3 : ℤ) ^ (s - 1) := one_le_pow₀ (by norm_num); linarith
      have jh1 : b₁.1 - 1 = b₂.1 - 1 := by
        rcases lt_trichotomy (b₁.1 - 1) (b₂.1 - 1) with h | h | h
        · exfalso; linarith [jnd (show a₁.1 - 1 < b₁.1 - 1 by omega)
            (show a₂.1 - 1 < b₂.1 - 1 by omega) h]
        · exact h
        · exfalso; linarith [jnd (show a₂.1 - 1 < b₂.1 - 1 by omega)
            (show a₁.1 - 1 < b₁.1 - 1 by omega) h]
      have hb : b₁ = b₂ := Fin.ext (by omega); subst hb
      exact ⟨heq_of_val a₁ a₂ (by rw [jn4, jnp]; linarith), rfl⟩
    · by_cases ha1e : a₁.1 + 2 = d
      · have je2 : a₂.1 + 2 = d := by
          by_contra h
          by_cases jcp : b₂.1 + 2 < d
          · linarith [jk.2.1 ha1e, jl.1 jcp]
          · by_cases jdz : b₂.1 + 2 = d
            · linarith [jk.2.1 ha1e, (jl.2.2.1 ⟨by omega, jdz⟩).1]
            · linarith [jk.2.1 ha1e, (jl.2.2.2 ⟨by omega, by omega⟩).1]
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      · by_cases hb1e : b₁.1 + 2 = d
        · have jdz : b₂.1 + 2 = d ∧ a₂.1 + 2 < d := by
            by_cases jcp : b₂.1 + 2 < d
            · exfalso; linarith [(jk.2.2.1 ⟨by omega, hb1e⟩).1, jl.1 jcp]
            · by_cases je2 : a₂.1 + 2 = d
              · exfalso; linarith [(jk.2.2.1 ⟨by omega, hb1e⟩).1, jl.2.1 je2]
              · by_cases h2 : b₂.1 + 2 = d
                · exact ⟨h2, by omega⟩
                · exfalso; linarith [(jk.2.2.1 ⟨by omega, hb1e⟩).2,
                    (jl.2.2.2 ⟨by omega, by omega⟩).1]
          have hb : b₁ = b₂ := Fin.ext (by omega); subst hb
          exact ⟨heq_of_val a₁ a₂ (by linarith), rfl⟩
        · have jje : b₁.1 + 1 = d := by omega
          have hb2l : b₂.1 + 1 = d ∧ a₂.1 + 2 < d := by
            by_cases jcp : b₂.1 + 2 < d
            · exfalso; linarith [(jk.2.2.2 ⟨by omega, jje⟩).1, jl.1 jcp]
            · by_cases je2 : a₂.1 + 2 = d
              · exfalso; linarith [(jk.2.2.2 ⟨by omega, jje⟩).1, jl.2.1 je2]
              · by_cases jdz : b₂.1 + 2 = d
                · exfalso; linarith [(jk.2.2.2 ⟨by omega, jje⟩).1,
                    (jl.2.2.1 ⟨by omega, jdz⟩).2]
                · exact ⟨by omega, by omega⟩
          have hb : b₁ = b₂ := Fin.ext (by omega); subst hb
          exact ⟨heq_of_val a₁ a₂ (by linarith), rfl⟩

private noncomputable def qt (d : ℕ) : Matd d :=
  Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - 2 / (d : ℝ)

private noncomputable def px (d : ℕ) : Matd d :=
  Matrix.of fun i j => qt d i j * (if j.1 = 1 then (-1 : ℝ) else 1)

private theorem pa1 (d : ℕ) : (qt d).transpose = qt d := by ext i j; simp [qt, eq_comm]

private theorem Zj {d : ℕ} (hd : 1 ≤ d) :
    qt d * qt d = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  ext i j; simp only [Matrix.mul_apply, qt, Matrix.of_apply, one_apply]
  have kc : ∑ k : Fin d, ((if i = k then (1 : ℝ) else 0) - 2 / (d : ℝ)) *
      ((if k = j then (1 : ℝ) else 0) - 2 / (d : ℝ)) =
      (if i = j then (1 : ℝ) else 0) - 2 / (d : ℝ) - 2 / (d : ℝ) +
      (d : ℝ) * (2 / (d : ℝ)) ^ 2 := by
    have h1 : ∀ k : Fin d, ((if i = k then (1 : ℝ) else 0) - 2 / (d : ℝ)) *
        ((if k = j then (1 : ℝ) else 0) - 2 / (d : ℝ)) =
        (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) -
        (2 / (d : ℝ)) * (if i = k then (1 : ℝ) else 0) -
        (2 / (d : ℝ)) * (if k = j then (1 : ℝ) else 0) + (2 / (d : ℝ)) ^ 2 := fun _ => by ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    simp
  rw [kc]
  field_simp
  ring

private theorem q2 {d : ℕ} (hd : 1 ≤ d) :
    px d * (px d).transpose = 1 := by
  have h : px d * (px d).transpose = qt d * qt d := by
    ext i j; simp only [Matrix.mul_apply, transpose_apply, px, Matrix.of_apply, qt]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k.1 = 1
    · simp only [hk, ↓reduceIte]
      have : (if j = k then (1 : ℝ) else 0) = (if k = j then (1 : ℝ) else 0) := by simp [eq_comm]
      rw [this]; ring
    · simp only [hk, ↓reduceIte]
      have : (if j = k then (1 : ℝ) else 0) = (if k = j then (1 : ℝ) else 0) := by simp [eq_comm]
      rw [this]; ring
  rw [h, Zj hd]

private theorem q3 {d : ℕ} (hd : 1 ≤ d) : (px d).transpose * px d = 1 := mul_eq_one_comm.mpr (q2 hd)

private theorem P4 {d : ℕ} (hd : 1 ≤ d) (w : Fin d → ℝ)
    (Kq : ∑ k : Fin d, w k = 0) {i j : Fin d} (hij : i ≠ j) :
    (px d * diagonal w * (px d).transpose) i j = -(2 / (d : ℝ)) * (w i + w j) := by
  have _ := hd
  have h1 : (px d * diagonal w * (px d).transpose) i j =
      ∑ k : Fin d, qt d i k * w k * qt d j k := by
    rw [Matrix.mul_apply]; refine sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, transpose_apply]; simp only [px, Matrix.of_apply]
    by_cases hk : k.1 = 1
    · simp [hk]
    · simp [hk]
  rw [h1]
  have h2 : ∀ k : Fin d, qt d i k * w k * qt d j k =
      (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) * w k -
      (2 / (d : ℝ)) * (if i = k then w k else 0) -
      (2 / (d : ℝ)) * (if j = k then w k else 0) +
      (2 / (d : ℝ)) ^ 2 * w k := fun k => by
    simp only [qt, Matrix.of_apply]; split_ifs <;> ring
  simp_rw [h2, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have h0 : ∑ k : Fin d,
      (if i = k then (1 : ℝ) else 0) * (if j = k then (1 : ℝ) else 0) * w k = 0 := by
    refine sum_eq_zero fun k _ => ?_
    by_cases hik : i = k
    · subst hik; simp [hij.symm]
    · simp [hik]
  rw [h0, Kq]
  simp
  ring

private noncomputable def pe (d : ℕ) : ℝ := 100 * (d : ℝ) * log (4 * (d : ℝ))

private noncomputable def zq (d : ℕ) : Matd d := diagonal fun i => exp (pe d * (pj d i : ℝ))

private noncomputable def Za (d : ℕ) : Matd d := px d * zq d * (px d).transpose

private theorem Qf {d : ℕ} (hd : 3 ≤ d) : (zq d).det = 1 := by
  rw [zq, det_diagonal, ← Real.exp_sum, ← mul_sum]
  have : ∑ i : Fin d, (pj d i : ℝ) = 0 := by exact_mod_cast Qo hd
  rw [this, mul_zero, exp_zero]

private theorem Wb {d : ℕ} (hd : 3 ≤ d) : (Za d).det = 1 := by
  have h1 : (px d).det * (px d).transpose.det = 1 := by rw [← det_mul, q2 (by omega), det_one]
  rw [Za, det_mul, det_mul, Qf hd, mul_one, h1]

private noncomputable def Zy {d : ℕ} (hd : 3 ≤ d) (t : ℝ) :
    GLd d :=
  expScaleGL t (Matrix.GeneralLinearGroup.mkOfDetNeZero (zq d) (by rw [Qf hd]; exact one_ne_zero))

private noncomputable def Z6 {d : ℕ} (hd : 3 ≤ d) (t : ℝ) :
    GLd d :=
  expScaleGL t (Matrix.GeneralLinearGroup.mkOfDetNeZero (Za d) (by rw [Wb hd]; exact one_ne_zero))

private noncomputable def ww {d : ℕ} (hd : 3 ≤ d) (t : ℝ) :
    Subgroup (GLd d) :=
  Subgroup.closure {Zy hd t, Z6 hd t}

private noncomputable def zj {d : ℕ} (hd : 3 ≤ d) (t : ℝ) :
    Subgroup (GLd d) where
  carrier := {g ∈ ww hd t | (g : Matd d).det = 1}
  one_mem' := ⟨Subgroup.one_mem _, by simp⟩
  mul_mem' {a b} ha hb :=
    ⟨Subgroup.mul_mem _ ha.1 hb.1, by rw [Units.val_mul, det_mul, ha.2, hb.2, one_mul]⟩
  inv_mem' {a} ha := by
    refine ⟨Subgroup.inv_mem _ ha.1, ?_⟩
    have h1 : a.val.det * (a⁻¹).val.det = 1 := by
      rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
    rw [ha.2, one_mul] at h1; exact h1

private theorem Pq {d : ℕ} (hd : 3 ≤ d) (t : ℝ) :
    ¬ IsZariskiDense (zj hd t : Set (GLd d)) := by
  intro hZ; let p : MPol d := (Matrix.of fun i j : Fin d => MvPolynomial.X (i, j)).det - 1
  have jg5 : ∀ g ∈ (zj hd t : Set (GLd d)),
      MvPolynomial.eval (fun ij => g.val ij.1 ij.2) p = 0 := by
    intro g hg; let φ := MvPolynomial.eval (fun ij : Fin d × Fin d => g.val ij.1 ij.2)
    have hdet : φ (Matrix.of fun i j : Fin d => MvPolynomial.X (i, j)).det = g.val.det := by
      rw [RingHom.map_det]; congr 1; ext i j; simp [φ]
    change φ p = 0; rw [map_sub, map_one, hdet, hg.2, sub_self]
  let g2 := Qw d 2 (by norm_num); have hg2 := hZ p jg5 g2
  let φ2 := MvPolynomial.eval (fun ij : Fin d × Fin d => g2.val ij.1 ij.2)
  have jlu : φ2 (Matrix.of fun i j : Fin d => MvPolynomial.X (i, j)).det = (2 : ℝ) ^ d := by
    rw [RingHom.map_det]
    have hmap : φ2.mapMatrix (Matrix.of fun i j : Fin d => MvPolynomial.X (i, j)) =
        (2 : ℝ) • (1 : Matd d) := by
      ext i j; simp [φ2, g2, Qw]
    rw [hmap, Matrix.det_smul, Fintype.card_fin, det_one, mul_one]
  change φ2 p = 0 at hg2; rw [map_sub, map_one, jlu] at hg2
  have : (8 : ℝ) ≤ (2 : ℝ) ^ d := by
    calc (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      _ ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
  linarith

private theorem W9 {k : ℕ} (w : Fin k → ℝ) (hw : Injective w)
    (c : Fin k → ℝ) (h0 : ∀ m : ℕ, ∑ i : Fin k, c i * exp ((m : ℝ) * w i) = 0) :
    c = 0 := by
  let x : Fin k → ℝ := fun i => exp (w i)
  have jl4 : Injective x := fun i j hij => hw (Real.exp_injective hij)
  let V : Matrix (Fin k) (Fin k) ℝ := Matrix.vandermonde x
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    refine Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr fun heq => ?_
    exact ne_of_lt (Finset.mem_Ioi.mp hj) (jl4 heq.symm)
  have kr : V.transpose.mulVec c = 0 := by
    ext m; simp only [Matrix.mulVec, dotProduct, transpose_apply, Pi.zero_apply]; rw [← h0 m.1]
    refine sum_congr rfl fun i _ => ?_
    dsimp only [V]; rw [Matrix.vandermonde_apply]
    have k7 : x i ^ m.1 = exp ((m.1 : ℝ) * w i) := by simp [x, ← exp_nat_mul]
    rw [k7, mul_comm]
  exact Matrix.eq_zero_of_mulVec_eq_zero (by rwa [Matrix.det_transpose]) kr

private theorem Qa {d : ℕ} (β : Fin d → ℝ) (q : MPol d) (g : Matd d)
    (hnat : ∀ m : ℕ, MvPolynomial.eval (fun ij : Fin d × Fin d =>
        (diagonal (fun i => exp ((m : ℝ) * β i)) * g) ij.1 ij.2) q = 0)
    (r : ℝ) :
    MvPolynomial.eval (fun ij : Fin d × Fin d =>
        (diagonal (fun i => exp (r * β i)) * g) ij.1 ij.2) q = 0 := by
  let weight : ((Fin d × Fin d) →₀ ℕ) → ℝ := fun μ => μ.sum fun ij e => (e : ℝ) * β ij.1
  let termCoeff : ((Fin d × Fin d) →₀ ℕ) → ℝ := fun μ =>
    MvPolynomial.coeff μ q * ∏ ij : Fin d × Fin d, (g ij.1 ij.2) ^ μ ij
  have jcz : ∀ s : ℝ, MvPolynomial.eval (fun ij : Fin d × Fin d =>
        (diagonal (fun i => exp (s * β i)) * g) ij.1 ij.2) q =
      ∑ μ ∈ q.support, termCoeff μ * exp (s * weight μ) := by
    intro s; rw [MvPolynomial.eval_eq']; refine sum_congr rfl fun μ _ => ?_
    simp only [Matrix.diagonal_mul, mul_pow, Finset.prod_mul_distrib, termCoeff]
    have kc : ∏ ij : Fin d × Fin d, exp (s * β ij.1) ^ μ ij = exp (s * weight μ) := by
      simp_rw [← exp_nat_mul]; rw [← Real.exp_sum]; congr 1
      simp only [weight, Finsupp.sum, mul_sum]
      refine (Finset.sum_subset (s₁ := μ.support) (Finset.subset_univ _)
        fun ij _ hij => ?_).symm.trans ?_
      · simp [Finsupp.notMem_support_iff.mp hij]
      · exact sum_congr rfl fun ij _ => by ring
    rw [kc]; ring
  let W : Finset ℝ := q.support.image weight; let eW : Fin W.card ≃ W := W.equivFin.symm
  let wVec : Fin W.card → ℝ := fun a => (eW a).1
  let cVec : Fin W.card → ℝ := fun a => ∑ μ ∈ q.support with weight μ = (eW a).1, termCoeff μ
  have je5 : ∀ s : ℝ, ∑ μ ∈ q.support, termCoeff μ * exp (s * weight μ) =
      ∑ a : Fin W.card, cVec a * exp (s * wVec a) := by
    intro s
    rw [← Finset.sum_fiberwise_of_maps_to (g := weight) (t := W)
      (fun μ hμ => Finset.mem_image_of_mem weight hμ)]
    have hfib : ∑ y ∈ W, ∑ μ ∈ q.support with weight μ = y, termCoeff μ * exp (s * weight μ) =
        ∑ y : W, (∑ μ ∈ q.support with weight μ = y.1, termCoeff μ) * exp (s * y.1) := by
      rw [← Finset.sum_coe_sort W]; refine sum_congr rfl fun y _ => ?_
      rw [sum_mul]; refine sum_congr rfl fun μ hμ => ?_
      rw [(Finset.mem_filter.mp hμ).2]
    rw [hfib]
    exact (Equiv.sum_comp eW fun y : W =>
      (∑ μ ∈ q.support with weight μ = y.1, termCoeff μ) * exp (s * y.1)).symm
  have hc0 : cVec = 0 := W9 wVec (fun a b hab => eW.injective (Subtype.ext hab)) cVec
    fun m => (je5 (m : ℝ)).symm.trans ((jcz (m : ℝ)).symm.trans (hnat m))
  rw [jcz r, je5 r, hc0]
  simp

section LieTrotter

open scoped Matrix.Norms.Operator

private theorem wc {d : ℕ} (X : Matd d) (hX : ‖X‖ ≤ 1) :
    ‖mexp X - (1 + X)‖ ≤ 2 * ‖X‖ ^ 2 := by
  let j9 : ℕ → Matd d := fun n => (n.factorial : ℝ)⁻¹ • X ^ n
  have jt : Summable fun n : ℕ => ‖j9 n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      (Real.summable_pow_div_factorial ‖X‖)
    rw [norm_smul, norm_of_nonneg (by positivity), div_eq_inv_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero]
      by_cases hd0 : d = 0
      · subst hd0
        have h0 : (1 : Matd 0) = 0 := Matrix.ext fun i => Fin.elim0 i
        simp [h0]
      · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
        rw [norm_one]
    · exact mul_le_mul_of_nonneg_left (norm_pow_le' X (Nat.pos_of_ne_zero hn)) (by positivity)
  have Jq : mexp X - (1 + X) = ∑' k : ℕ, j9 (k + 2) := by
    dsimp only [mexp]; rw [exp_eq_tsum (𝕂 := ℝ)]
    have jx := jt.of_norm.sum_add_tsum_nat_add 2
    have h01 : ∑ i ∈ range 2, j9 i = 1 + X := by simp [sum_range_succ, j9]
    rw [h01] at jx; exact (eq_sub_of_add_eq' jx).symm
  have ki : ∀ k : ℕ, (2 : ℝ) ^ (k + 1) ≤ ((k + 2).factorial : ℝ) := by
    intro k; induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ', show k + 1 + 2 = (k + 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      have : (2 : ℝ) ≤ ((k + 2 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 3 by omega)
      nlinarith
  have Ku : ∀ k : ℕ, ‖j9 (k + 2)‖ ≤ ‖X‖ ^ 2 * ((1 / 2 : ℝ) ^ (k + 1)) := by
    intro k
    have k7 : ‖X ^ (k + 2)‖ ≤ ‖X‖ ^ 2 := by
      calc ‖X ^ (k + 2)‖ ≤ ‖X‖ ^ (k + 2) := norm_pow_le' X (by omega)
        _ = ‖X‖ ^ 2 * ‖X‖ ^ k := by rw [pow_add, mul_comm]
        _ ≤ ‖X‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg X) hX) (sq_nonneg _)
        _ = ‖X‖ ^ 2 := mul_one _
    have kw : (((k + 2).factorial : ℝ)⁻¹) ≤ (1 / 2 : ℝ) ^ (k + 1) := by
      rw [one_div, inv_pow]; exact inv_anti₀ (by positivity) (ki k)
    dsimp [j9]; rw [norm_smul, norm_of_nonneg (by positivity), mul_comm (‖X‖ ^ 2)]
    exact mul_le_mul kw k7 (norm_nonneg _) (by positivity)
  have jft : Summable fun k : ℕ => ‖X‖ ^ 2 * ((1 / 2 : ℝ) ^ (k + 1)) := by
    have hg1 : Summable fun k : ℕ => (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right (1 / 2 : ℝ)
    exact (hg1.congr fun k => (pow_succ (1 / 2 : ℝ) k).symm).mul_left (‖X‖ ^ 2)
  rw [Jq]
  calc ‖∑' k : ℕ, j9 (k + 2)‖
      ≤ ∑' k : ℕ, ‖j9 (k + 2)‖ := norm_tsum_le_tsum_norm (jt.comp_injective (add_left_injective 2))
    _ ≤ ∑' k : ℕ, ‖X‖ ^ 2 * ((1 / 2 : ℝ) ^ (k + 1)) :=
        (jt.comp_injective (add_left_injective 2)).tsum_le_tsum Ku jft
    _ = ‖X‖ ^ 2 * ∑' k : ℕ, (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := by
        simp_rw [pow_succ]; rw [tsum_mul_left]
    _ = ‖X‖ ^ 2 := by
        rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    _ ≤ 2 * ‖X‖ ^ 2 := by linarith [sq_nonneg ‖X‖]

private theorem Pz {d : ℕ} (hd : 1 ≤ d) (X : Matd d) :
    ‖mexp X‖ ≤ exp ‖X‖ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; let j9 : ℕ → Matd d := fun n => (n.factorial : ℝ)⁻¹ • X ^ n
  have hle : ∀ n : ℕ, ‖j9 n‖ ≤ ‖X‖ ^ n / (n.factorial : ℝ) := fun n => by
    dsimp [j9]; rw [norm_smul, norm_of_nonneg (by positivity), div_eq_inv_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · exact mul_le_mul_of_nonneg_left (norm_pow_le' X (Nat.pos_of_ne_zero hn)) (by positivity)
  have jt : Summable fun n : ℕ => ‖j9 n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (Real.summable_pow_div_factorial ‖X‖)
  dsimp only [mexp]; rw [exp_eq_tsum (𝕂 := ℝ), Real.exp_eq_exp_ℝ, exp_eq_tsum (𝕂 := ℝ)]
  calc ‖∑' n : ℕ, j9 n‖ ≤ ∑' n : ℕ, ‖j9 n‖ := norm_tsum_le_tsum_norm jt
    _ ≤ ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • ‖X‖ ^ n :=
        jt.tsum_le_tsum (fun n => by simpa [div_eq_inv_mul] using hle n)
          (by simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial ‖X‖)

private theorem Pr {d : ℕ} (P Q : Matd d)
    {R : ℝ} (hR : 0 ≤ R) (hP : ‖P‖ ≤ R) (hQ : ‖Q‖ ≤ R) (n : ℕ) :
    ‖P ^ n - Q ^ n‖ ≤ (n : ℝ) * R ^ (n - 1) * ‖P - Q‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have jx : P ^ (n + 1) - Q ^ (n + 1) = P ^ n * (P - Q) + (P ^ n - Q ^ n) * Q := by
      simp [pow_succ, mul_sub, sub_mul]
    have hPn : ‖P ^ n‖ ≤ R ^ n := (norm_pow_le' P (Nat.pos_of_ne_zero hn)).trans
      (pow_le_pow_left₀ (norm_nonneg P) hP n)
    have k7 : R ^ (n - 1) * R = R ^ n := by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
    have jh6 : R ^ n * ‖P - Q‖ + (n : ℝ) * R ^ (n - 1) * ‖P - Q‖ * R =
        ((n + 1 : ℕ) : ℝ) * R ^ n * ‖P - Q‖ := by
      push_cast
      calc R ^ n * ‖P - Q‖ + (n : ℝ) * R ^ (n - 1) * ‖P - Q‖ * R
          = R ^ n * ‖P - Q‖ + (n : ℝ) * (R ^ (n - 1) * R) * ‖P - Q‖ := by ring
        _ = R ^ n * ‖P - Q‖ + (n : ℝ) * R ^ n * ‖P - Q‖ := by rw [k7]
        _ = ((n : ℝ) + 1) * R ^ n * ‖P - Q‖ := by ring
    calc ‖P ^ (n + 1) - Q ^ (n + 1)‖
        ≤ ‖P ^ n * (P - Q)‖ + ‖(P ^ n - Q ^ n) * Q‖ := by rw [jx]; exact norm_add_le _ _
      _ ≤ ‖P ^ n‖ * ‖P - Q‖ + ‖P ^ n - Q ^ n‖ * ‖Q‖ :=
          add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ ≤ R ^ n * ‖P - Q‖ + ((n : ℝ) * R ^ (n - 1) * ‖P - Q‖) * R :=
          add_le_add (mul_le_mul_of_nonneg_right hPn (norm_nonneg _))
            (mul_le_mul ih hQ (norm_nonneg _) (by positivity))
      _ = ((n + 1 : ℕ) : ℝ) * R ^ n * ‖P - Q‖ := jh6

private theorem Qp {d : ℕ} (A : Matd d) (i j : Fin d) : |A i j| ≤ ‖A‖ := by
  have h1 : |A i j| ≤ ∑ k : Fin d, |A i k| :=
    single_le_sum (fun k _ => abs_nonneg (A i k)) (mem_univ j)
  have h2 : (∑ k : Fin d, ‖A i k‖₊ : NNReal) ≤ ‖A‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact Finset.le_sup (f := fun i : Fin d => ∑ k : Fin d, ‖A i k‖₊) (mem_univ i)
  have h3 : ((∑ k : Fin d, ‖A i k‖₊ : NNReal) : ℝ) ≤ (‖A‖₊ : ℝ) := NNReal.coe_le_coe.mpr h2
  have Jq : ((∑ k : Fin d, ‖A i k‖₊ : NNReal) : ℝ) = ∑ k : Fin d, |A i k| := by
    rw [NNReal.coe_sum]; rfl
  rw [Jq, coe_nnnorm] at h3; exact h1.trans h3

private theorem z3 {d : ℕ} (F : ℕ → Matd d) (L : Matd d)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖F n - L‖ < ε) :
    Tendsto F atTop (nhds L) := by
  change Tendsto (fun n => fun i j => F n i j) atTop (nhds fun i j => L i j)
  rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j; rw [tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => lt_of_le_of_lt (by
    simpa [Real.dist_eq] using Qp (F n - L) i j) (hN n hn)⟩

private theorem Zf {d : ℕ} (hd : 1 ≤ d) (X Y : Matd d) :
    Tendsto (fun n : ℕ => (mexp ((n : ℝ)⁻¹ • X) * mexp ((n : ℝ)⁻¹ • Y)) ^ n)
      atTop (nhds (mexp (X + Y))) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; let M : ℝ := ‖X‖ + ‖Y‖ + 1
  have hM : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg X, norm_nonneg Y]
  apply z3; intro ε hε; let C : ℝ := 15 * M ^ 2 * exp (2 * M)
  have hC : 0 < C := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max M (C / ε))
  refine ⟨N + 1, fun n hn => ?_⟩
  have J9 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have jhy : M < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _)
    (lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ n by omega)))
  have ks : (n : ℝ)⁻¹ * M ≤ 1 := by rw [inv_mul_le_iff₀ J9, mul_one]; exact le_of_lt jhy
  have hXn : ‖(n : ℝ)⁻¹ • X‖ ≤ 1 := by
    rw [norm_smul, norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by dsimp [M]; linarith [norm_nonneg Y])
      (by positivity)).trans ks
  have hYn : ‖(n : ℝ)⁻¹ • Y‖ ≤ 1 := by
    rw [norm_smul, norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (by dsimp [M]; linarith [norm_nonneg X])
      (by positivity)).trans ks
  have hXYn : ‖(n : ℝ)⁻¹ • (X + Y)‖ ≤ 1 := by
    rw [norm_smul, norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le X Y).trans (by dsimp [M]; linarith))
      (by positivity)).trans ks
  let eX := mexp ((n : ℝ)⁻¹ • X) - (1 + (n : ℝ)⁻¹ • X)
  let eY := mexp ((n : ℝ)⁻¹ • Y) - (1 + (n : ℝ)⁻¹ • Y)
  let eXY := mexp ((n : ℝ)⁻¹ • (X + Y)) - (1 + (n : ℝ)⁻¹ • (X + Y)); let s := (n : ℝ)⁻¹
  have ji : 0 < s := by positivity
  have hMs : s * M ≤ 1 := ks
  have heX : ‖eX‖ ≤ 2 * (s * M) ^ 2 := (wc _ hXn).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by
      rw [norm_smul, norm_of_nonneg (le_of_lt ji)]
      exact mul_le_mul_of_nonneg_left (by dsimp [M]; linarith [norm_nonneg Y])
        (le_of_lt ji)) 2) (by norm_num))
  have heY : ‖eY‖ ≤ 2 * (s * M) ^ 2 := (wc _ hYn).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by
      rw [norm_smul, norm_of_nonneg (le_of_lt ji)]
      exact mul_le_mul_of_nonneg_left (by dsimp [M]; linarith [norm_nonneg X])
        (le_of_lt ji)) 2) (by norm_num))
  have heXY : ‖eXY‖ ≤ 2 * (s * M) ^ 2 := (wc _ hXYn).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (by
      rw [norm_smul, norm_of_nonneg (le_of_lt ji)]
      exact mul_le_mul_of_nonneg_left ((norm_add_le X Y).trans (by dsimp [M]; linarith))
        (le_of_lt ji)) 2) (by norm_num))
  let P := mexp (s • X) * mexp (s • Y); let Q := mexp (s • (X + Y))
  have jk0 : P - Q = (s • X) * (s • Y) + (1 + s • X) * eY + eX * (1 + s • Y) + eX * eY - eXY := by
    have hx : mexp (s • X) = (1 + s • X) + eX := (add_sub_cancel _ _).symm
    have hy : mexp (s • Y) = (1 + s • Y) + eY := (add_sub_cancel _ _).symm
    have hxy : mexp (s • (X + Y)) = (1 + s • X + s • Y) + eXY := by
      have h0 : mexp (s • (X + Y)) = (1 + s • (X + Y)) + eXY := (add_sub_cancel _ _).symm
      have h1 : (1 : Matd d) + s • (X + Y) = 1 + s • X + s • Y := by rw [smul_add, add_assoc]
      rwa [h1] at h0
    change mexp (s • X) * mexp (s • Y) - mexp (s • (X + Y)) = _; rw [hx, hy, hxy]
    simp only [add_mul, mul_add, one_mul, mul_one]
    abel
  have h1X : ‖(1 : Matd d) + s • X‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h1Y : ‖(1 : Matd d) + s • Y‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have jph : ‖(s • X) * (s • Y)‖ ≤ (s * M) ^ 2 := by
    calc ‖(s • X) * (s • Y)‖ ≤ ‖s • X‖ * ‖s • Y‖ := norm_mul_le _ _
      _ ≤ (s * M) * (s * M) := mul_le_mul
          (by rw [norm_smul, norm_of_nonneg (le_of_lt ji)]
              exact mul_le_mul_of_nonneg_left (by dsimp [M]; linarith [norm_nonneg Y])
                (le_of_lt ji))
          (by rw [norm_smul, norm_of_nonneg (le_of_lt ji)]
              exact mul_le_mul_of_nonneg_left (by dsimp [M]; linarith [norm_nonneg X])
                (le_of_lt ji))
          (norm_nonneg _) (by positivity)
      _ = (s * M) ^ 2 := (sq _).symm
  have heXeY : ‖eX * eY‖ ≤ 4 * (s * M) ^ 2 := by
    calc ‖eX * eY‖ ≤ ‖eX‖ * ‖eY‖ := norm_mul_le _ _
      _ ≤ (2 * (s * M) ^ 2) * (2 * (s * M) ^ 2) :=
          mul_le_mul heX heY (norm_nonneg _) (by positivity)
      _ = 4 * (s * M) ^ 2 * (s * M) ^ 2 := by ring
      _ ≤ 4 * (s * M) ^ 2 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (sq_le_one_iff₀ (mul_nonneg (le_of_lt ji) (by linarith))).mpr hMs
      _ = 4 * (s * M) ^ 2 := mul_one _
  have hPQ : ‖P - Q‖ ≤ 15 * (s * M) ^ 2 := by
    have jf7 : ‖P - Q‖ ≤ ‖(s • X) * (s • Y)‖ + ‖(1 + s • X) * eY‖ +
        ‖eX * (1 + s • Y)‖ + ‖eX * eY‖ + ‖eXY‖ := by
      rw [jk0]
      exact (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left
          ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)) _)) _)
    have ha : ‖(1 + s • X) * eY‖ ≤ 4 * (s * M) ^ 2 :=
      (norm_mul_le _ _).trans (by nlinarith [norm_nonneg eY])
    have hb : ‖eX * (1 + s • Y)‖ ≤ 4 * (s * M) ^ 2 :=
      (norm_mul_le _ _).trans (by nlinarith [norm_nonneg eX])
    linarith
  have jm2 : ‖P‖ ≤ exp (2 * s * M) := by
    calc ‖P‖ ≤ ‖mexp (s • X)‖ * ‖mexp (s • Y)‖ := norm_mul_le _ _
      _ ≤ exp ‖s • X‖ * exp ‖s • Y‖ := mul_le_mul (Pz hd _) (Pz hd _)
          (norm_nonneg _) (by positivity)
      _ = exp (‖s • X‖ + ‖s • Y‖) := (exp_add _ _).symm
      _ ≤ exp (2 * s * M) := Real.exp_le_exp.mpr (by
          rw [norm_smul, norm_smul, norm_of_nonneg (le_of_lt ji)]
          nlinarith [show ‖X‖ + ‖Y‖ ≤ M by dsimp [M]; linarith])
  have jmp : ‖Q‖ ≤ exp (2 * s * M) := (Pz hd _).trans (Real.exp_le_exp.mpr (by
      rw [norm_smul, norm_of_nonneg (le_of_lt ji)]
      have : ‖X + Y‖ ≤ M := (norm_add_le X Y).trans (by dsimp [M]; linarith)
      nlinarith))
  have hQn : Q ^ n = mexp (X + Y) := by
    have k7 : ∀ k : ℕ, Q ^ k = mexp ((k : ℝ) • (s • (X + Y))) := by
      intro k; induction k with
      | zero => simp [NormedSpace.exp_zero]
      | succ k ih =>
        rw [pow_succ, ih]
        refine (NormedSpace.exp_add_of_commute
          ((Commute.refl (s • (X + Y))).smul_left (k : ℝ))).symm.trans ?_
        congr 1; push_cast; rw [add_smul, one_smul]
    rw [k7 n, smul_smul, show (n : ℝ) * s = 1 from mul_inv_cancel₀ (ne_of_gt J9), one_smul]
  rw [← hQn]
  have jn2 : exp (2 * s * M) ^ (n - 1) ≤ exp (2 * M) := by
    rw [← exp_nat_mul]; apply Real.exp_le_exp.mpr
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    calc ((n - 1 : ℕ) : ℝ) * (2 * s * M)
        ≤ (n : ℝ) * (2 * (n : ℝ)⁻¹ * M) := mul_le_mul_of_nonneg_right hle (by positivity)
      _ = 2 * M := by field_simp
  calc ‖P ^ n - Q ^ n‖
      ≤ (n : ℝ) * exp (2 * s * M) ^ (n - 1) * ‖P - Q‖ := Pr P Q (by positivity) jm2 jmp n
    _ ≤ (n : ℝ) * exp (2 * M) * (15 * (s * M) ^ 2) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left jn2 (by positivity)
        · exact hPQ
        · exact norm_nonneg _
        · positivity
    _ = C / (n : ℝ) := by
        dsimp [C, s]
        field_simp
    _ < ε := by
        rw [div_lt_iff₀ J9]
        have hlt : C / ε < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _)
          (lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ n by omega)))
        have := (div_lt_iff₀ hε).mp hlt; linarith

private theorem Wh {d : ℕ} (hd : 1 ≤ d) (X Y : Matd d) :
    Tendsto (fun m : ℕ => ((m + 1 : ℕ) : ℝ) • (mexp (((m + 1 : ℕ) : ℝ)⁻¹ • X) * Y *
          mexp (-(((m + 1 : ℕ) : ℝ)⁻¹ • X)) - Y))
      atTop (nhds (X * Y - Y * X)) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; apply z3; intro ε hε; let M : ℝ := ‖X‖ + ‖Y‖ + 1
  let C : ℝ := 13 * M ^ 3; obtain ⟨N, hN⟩ := exists_nat_gt (max M (C / ε))
  refine ⟨N, fun m hm => ?_⟩
  let s : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹; have K7 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have ji : 0 < s := by positivity
  have joq : M < ((m + 1 : ℕ) : ℝ) := lt_of_le_of_lt (le_max_left _ _)
    (lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ m + 1 by omega)))
  have hMs : s * M ≤ 1 := (inv_mul_le_iff₀ K7).mpr (by linarith)
  have hXle : ‖X‖ ≤ M := by dsimp [M]; linarith [norm_nonneg Y]
  have jhc : ‖Y‖ ≤ M := by dsimp [M]; linarith [norm_nonneg X]
  have hsX : ‖s • X‖ ≤ s * M := by
    rw [norm_smul, norm_of_nonneg (le_of_lt ji)]; exact mul_le_mul_of_nonneg_left hXle (le_of_lt ji)
  have jly : ‖s • X‖ ≤ 1 := hsX.trans hMs; have jng : ‖-(s • X)‖ ≤ 1 := (norm_neg _).le.trans jly
  let e1 := mexp (s • X) - (1 + s • X); let e2 := mexp (-(s • X)) - (1 - s • X)
  have he1 : ‖e1‖ ≤ 2 * (s * M) ^ 2 := (wc _ jly).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsX 2) (by norm_num))
  have he2 : ‖e2‖ ≤ 2 * (s * M) ^ 2 := by
    have h := wc (-(s • X)) jng; rw [norm_neg, ← sub_eq_add_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsX 2) (by norm_num))
  have jh6 : mexp (s • X) * Y * mexp (-(s • X)) - Y - s • (X * Y - Y * X) =
      -(s • X * Y * (s • X)) + (1 + s • X) * Y * e2 + e1 * Y * (1 - s • X) + e1 * Y * e2 := by
    have h1 : mexp (s • X) = (1 + s • X) + e1 := (add_sub_cancel _ _).symm
    have h2 : mexp (-(s • X)) = (1 - s • X) + e2 := (add_sub_cancel _ _).symm
    change mexp (s • X) * Y * mexp (-(s • X)) - Y - s • (X * Y - Y * X) = _; rw [h1, h2]
    simp only [add_mul, mul_add, mul_sub, one_mul, mul_one, smul_sub, smul_add,
      smul_mul_assoc, mul_smul_comm]
    abel
  have h1p : ‖(1 : Matd d) + s • X‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h1m : ‖(1 : Matd d) - s • X‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have ht1 : ‖-(s • X * Y * (s • X))‖ ≤ s ^ 2 * M ^ 3 := by
    rw [norm_neg]
    calc ‖s • X * Y * (s • X)‖ ≤ ‖s • X‖ * ‖Y‖ * ‖s • X‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (s * M) * M * (s * M) := mul_le_mul (mul_le_mul hsX jhc (norm_nonneg _) (by positivity))
          hsX (norm_nonneg _) (by positivity)
      _ = s ^ 2 * M ^ 3 := by ring
  have ht2 : ‖(1 + s • X) * Y * e2‖ ≤ 4 * s ^ 2 * M ^ 3 := by
    calc ‖(1 + s • X) * Y * e2‖ ≤ ‖1 + s • X‖ * ‖Y‖ * ‖e2‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 2 * M * (2 * (s * M) ^ 2) := mul_le_mul
          (mul_le_mul h1p jhc (norm_nonneg _) (by positivity))
          he2 (norm_nonneg _) (by positivity)
      _ = 4 * s ^ 2 * M ^ 3 := by ring
  have ht3 : ‖e1 * Y * (1 - s • X)‖ ≤ 4 * s ^ 2 * M ^ 3 := by
    calc ‖e1 * Y * (1 - s • X)‖ ≤ ‖e1‖ * ‖Y‖ * ‖1 - s • X‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (2 * (s * M) ^ 2) * M * 2 := mul_le_mul
          (mul_le_mul he1 jhc (norm_nonneg _) (by positivity))
          h1m (norm_nonneg _) (by positivity)
      _ = 4 * s ^ 2 * M ^ 3 := by ring
  have ht4 : ‖e1 * Y * e2‖ ≤ 4 * s ^ 2 * M ^ 3 := by
    calc ‖e1 * Y * e2‖ ≤ ‖e1‖ * ‖Y‖ * ‖e2‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ (2 * (s * M) ^ 2) * M * (2 * (s * M) ^ 2) := mul_le_mul
          (mul_le_mul he1 jhc (norm_nonneg _) (by positivity))
          he2 (norm_nonneg _) (by positivity)
      _ = 4 * s ^ 2 * M ^ 3 * (s * M) ^ 2 := by ring
      _ ≤ 4 * s ^ 2 * M ^ 3 * 1 := mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg (le_of_lt ji) (show (0 : ℝ) ≤ M by
            dsimp [M]; linarith [norm_nonneg X, norm_nonneg Y])]) (by positivity)
      _ = 4 * s ^ 2 * M ^ 3 := mul_one _
  have kf : ((m + 1 : ℕ) : ℝ) • (mexp (s • X) * Y * mexp (-(s • X)) - Y) - (X * Y - Y * X) =
      ((m + 1 : ℕ) : ℝ) • (mexp (s • X) * Y * mexp (-(s • X)) - Y - s • (X * Y - Y * X)) := by
    have hms : ((m + 1 : ℕ) : ℝ) • (s • (X * Y - Y * X)) = X * Y - Y * X := by
      rw [smul_smul, show ((m + 1 : ℕ) : ℝ) * s = 1 from mul_inv_cancel₀ (ne_of_gt K7), one_smul]
    have jf7 := smul_sub ((m + 1 : ℕ) : ℝ)
      (mexp (s • X) * Y * mexp (-(s • X)) - Y) (s • (X * Y - Y * X))
    rw [hms] at jf7; exact jf7.symm
  let rem := -(s • X * Y * (s • X)) + (1 + s • X) * Y * e2 + e1 * Y * (1 - s • X) + e1 * Y * e2
  have je0 : ((m + 1 : ℕ) : ℝ) • (mexp (s • X) * Y * mexp (-(s • X)) - Y) - (X * Y - Y * X) =
      ((m + 1 : ℕ) : ℝ) • rem := kf.trans (congrArg _ jh6)
  rw [je0, norm_smul, norm_of_nonneg (le_of_lt K7)]
  have jhg : ‖rem‖ ≤ 13 * s ^ 2 * M ^ 3 := by
    have t1 := norm_add_le (-(s • X * Y * (s • X)) + (1 + s • X) * Y * e2 +
      e1 * Y * (1 - s • X)) (e1 * Y * e2)
    have t2 := norm_add_le (-(s • X * Y * (s • X)) + (1 + s • X) * Y * e2) (e1 * Y * (1 - s • X))
    have t3 := norm_add_le (-(s • X * Y * (s • X))) ((1 + s • X) * Y * e2)
    dsimp only [rem]; linarith
  calc ((m + 1 : ℕ) : ℝ) * ‖rem‖
      ≤ ((m + 1 : ℕ) : ℝ) * (13 * s ^ 2 * M ^ 3) := mul_le_mul_of_nonneg_left jhg (le_of_lt K7)
    _ = C / ((m + 1 : ℕ) : ℝ) := by dsimp [C, s]; field_simp
    _ < ε := by
        rw [div_lt_iff₀ K7]
        have hlt : C / ε < ((m + 1 : ℕ) : ℝ) := lt_of_le_of_lt (le_max_right _ _)
          (lt_of_lt_of_le hN (by exact_mod_cast (show N ≤ m + 1 by omega)))
        have := (div_lt_iff₀ hε).mp hlt; linarith

private theorem Ww {d : ℕ} {U : Matd d} (hU1 : U * U.transpose = 1) (hU2 : U.transpose * U = 1)
    (X : Matd d) :
    mexp (U * X * U.transpose) = U * mexp X * U.transpose := by
  let u : (Matd d)ˣ := ⟨U, U.transpose, hU1, hU2⟩; simpa [u] using Matrix.exp_units_conj u X

private theorem Wi {d : ℕ} {i j : Fin d} (hij : i ≠ j) (c : ℝ) :
    mexp (c • Matrix.single i j (1 : ℝ)) = transvection i j c := by
  have hnil : (Matrix.single i j c) * (Matrix.single i j c) = 0 := by
    ext a b; simp only [Matrix.mul_apply, single_apply, Matrix.zero_apply]
    refine sum_eq_zero fun k _ => ?_
    split_ifs with h1 h2
    · exact absurd (h2.1.trans h1.2.symm) hij
    · ring
    · ring
    · ring
  have hsm : c • Matrix.single i j (1 : ℝ) = Matrix.single i j c := by ext a b; simp [single_apply]
  have hsq : (Matrix.single i j c) ^ 2 = 0 := by rw [sq, hnil]
  rw [hsm]; dsimp only [mexp]; rw [exp_eq_tsum (𝕂 := ℝ)]
  have Ke : ∀ n : ℕ, n ∉ range 2 → ((n.factorial : ℝ)⁻¹ • (Matrix.single i j c) ^ n) = 0 := by
    intro n hn; have h2 : 2 ≤ n := by simp only [Finset.mem_range, not_lt] at hn; exact hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h2
    rw [pow_add, hsq, zero_mul, smul_zero]
  change (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • (Matrix.single i j c) ^ n) = _; rw [tsum_eq_sum Ke]
  simp [sum_range_succ, transvection]

private theorem Qy {d : ℕ} (hd : 3 ≤ d) (P : Matd d → Prop) (jhe : P 1)
    (kr : ∀ A B, P A → P B → P (A * B))
    (ja0 : ∀ (i j : Fin d), i ≠ j → ∀ c : ℝ, P (transvection i j c))
    (M : Matd d) (hM : M.det = 1) : P M := by
  have jbi : ∀ (i j : Fin d), i ≠ j → ∀ c : ℝ, c ≠ 0 →
      P (diagonal (Function.update (Function.update (fun _ => (1 : ℝ)) i c) j c⁻¹)) := by
    intro i j hij c hc
    have heq : diagonal (Function.update (Function.update (fun _ => (1 : ℝ)) i c) j c⁻¹) =
        transvection i j (c - 1) * transvection j i 1 *
          transvection i j (c⁻¹ - 1) * transvection j i (-c) := by
      have jcm : ∀ (a b b' c' : Fin d) (x y : ℝ), b ≠ b' →
          Matrix.single a b x * Matrix.single b' c' y = 0 := fun a b b' c' x y hne => by
        ext u v; simp only [Matrix.mul_apply, single_apply, Matrix.zero_apply]
        refine sum_eq_zero fun k _ => ?_
        split_ifs with h1 h2
        · exact absurd (h1.2.trans h2.1.symm) hne
        · ring
        · ring
        · ring
      have h1 : transvection i j (c - 1) * transvection j i 1 =
          1 + Matrix.single i j (c - 1) + Matrix.single j i 1 + Matrix.single i i (c - 1) := by
        simp only [transvection, add_mul, mul_add, one_mul, mul_one,
          Matrix.single_mul_single_same, mul_one, add_assoc]
      have h2 : (1 + Matrix.single i j (c - 1) + Matrix.single j i 1 +
          Matrix.single i i (c - 1)) * transvection i j (c⁻¹ - 1) =
          1 + Matrix.single i i (c - 1) + Matrix.single j i 1 + Matrix.single j j (c⁻¹ - 1) := by
        simp only [transvection, mul_add, add_mul, mul_one, one_mul,
          Matrix.single_mul_single_same, jcm i j i j _ _ hij.symm, add_zero]
        ext u v; simp only [Matrix.add_apply, single_apply]; by_cases h : i = u ∧ j = v
        · rcases h with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, hij, hij.symm, and_false, false_and, add_zero]
          field_simp; ring
        · simp only [h, ↓reduceIte]; ring
      have h3 : (1 + Matrix.single i i (c - 1) + Matrix.single j i 1 +
          Matrix.single j j (c⁻¹ - 1)) * transvection j i (-c) =
          1 + Matrix.single i i (c - 1) + Matrix.single j j (c⁻¹ - 1) := by
        simp only [transvection, mul_add, add_mul, mul_one, one_mul,
          Matrix.single_mul_single_same, jcm i i j i _ _ hij,
          jcm j i j i _ _ hij, add_zero]
        ext u v; simp only [Matrix.add_apply, single_apply]; by_cases h : j = u ∧ i = v
        · rcases h with ⟨rfl, rfl⟩
          simp only [and_self, ↓reduceIte, hij, hij.symm, and_false, false_and, add_zero]
          field_simp; ring
        · simp only [h, ↓reduceIte]; ring
      rw [h1, h2, h3]; ext u v
      simp only [Matrix.diagonal_apply, Matrix.add_apply, one_apply, single_apply,
        Function.update_apply]
      by_cases huv : u = v
      · subst huv
        by_cases hui : u = i
        · subst hui; simp [hij, hij.symm]
        · by_cases huj : u = j
          · subst huj; simp [hij]
          · simp [hui, huj, Ne.symm hui, Ne.symm huj]
      · have hni : ¬ (i = u ∧ i = v) := fun h => huv (h.1.symm.trans h.2)
        have hnj : ¬ (j = u ∧ j = v) := fun h => huv (h.1.symm.trans h.2)
        rw [if_neg huv, if_neg huv, if_neg hni, if_neg hnj]; ring
    rw [heq]
    exact kr _ _ (kr _ _ (kr _ _ (ja0 i j hij (c - 1)) (ja0 j i hij.symm 1))
      (ja0 i j hij (c⁻¹ - 1))) (ja0 j i hij.symm (-c))
  have jkk : ∀ D : Fin d → ℝ, (∏ k : Fin d, D k) = 1 → P (diagonal D) := by
    intro D hD
    have hne : ∀ k : Fin d, D k ≠ 0 := fun k hk => by
      have := Finset.prod_eq_zero (mem_univ k) hk; rw [hD] at this; exact one_ne_zero this
    have hind : ∀ (m : ℕ) (D' : Fin d → ℝ), (∀ k, D' k ≠ 0) → (∏ k, D' k) = 1 →
        (∀ k : Fin d, m ≤ k.1 → D' k = 1) → P (diagonal D') := by
      intro m
      induction m with
      | zero =>
        intro D' _ _ Jl
        have : diagonal D' = 1 := by
          ext i j; by_cases h : i = j
          · subst h; simp [Jl i (Nat.zero_le _)]
          · simp [diagonal_apply_ne _ h, one_apply_ne h]
        rw [this]; exact jhe
      | succ m ih =>
        intro D' hne' hprod' hall'; by_cases hmd : d ≤ m
        · exact ih D' hne' hprod' fun k _ => hall' k (by omega)
        push Not at hmd
        rcases eq_or_ne m 0 with rfl | hm0
        · have h0 : D' ⟨0, by omega⟩ = 1 := by
            have : (∏ k : Fin d, D' k) = D' ⟨0, by omega⟩ := by
              rw [Finset.prod_eq_single ⟨0, by omega⟩]
              · intro k _ hk
                exact hall' k (Nat.one_le_iff_ne_zero.mpr fun h0 => hk (Fin.ext h0))
              · simp
            linarith
          exact ih D' hne' hprod' fun k _ => by
            rcases eq_or_ne k.1 0 with hk0 | hk0
            · rwa [show k = ⟨0, by omega⟩ from Fin.ext hk0]
            · exact hall' k (by omega)
        · let km : Fin d := ⟨m, hmd⟩
          let k0 : Fin d := ⟨0, by omega⟩; have jd4 : km ≠ k0 := fun h => hm0 (congrArg Fin.val h)
          let c := D' km
          let D'' : Fin d → ℝ := fun k => if k = km then 1 else if k = k0 then D' k0 * c else D' k
          have ki : diagonal D' = diagonal D'' * diagonal
                (Function.update (Function.update (fun _ => (1 : ℝ)) km c) k0 c⁻¹) := by
            rw [diagonal_mul_diagonal]; congr 1; ext k; by_cases h1 : k = km
            · subst h1; simp [D'', jd4, c]
            · by_cases h2 : k = k0
              · subst h2; simp [D'', h1, c, mul_assoc, mul_inv_cancel₀ (hne' km)]
              · simp [D'', h1, h2]
          have hprod'' : (∏ k : Fin d, D'' k) = 1 := by
            have hdet := congrArg Matrix.det ki; simp only [det_mul, det_diagonal] at hdet
            have hp2 : (∏ k : Fin d,
                Function.update (Function.update (fun _ => (1 : ℝ)) km c) k0 c⁻¹ k) = 1 := by
              rw [← Finset.mul_prod_erase _ _ (mem_univ k0),
                ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨jd4, mem_univ km⟩)]
              have jfa : ∏ x ∈ (Finset.univ.erase k0).erase km,
                  Function.update (Function.update (fun _ => (1 : ℝ)) km c) k0 c⁻¹ x = 1 :=
                Finset.prod_eq_one fun x hx => by
                  have hx1 : x ≠ km := (Finset.mem_erase.mp hx).1
                  have hx2 : x ≠ k0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                  simp [update_of_ne hx2, update_of_ne hx1]
              rw [jfa, mul_one, update_self, update_of_ne jd4,
                update_self, inv_mul_cancel₀ (hne' km)]
            rw [hprod', hp2, mul_one] at hdet; exact hdet.symm
          rw [ki]
          refine kr _ _ (ih D'' (fun k => ?_) hprod'' fun k hk => ?_) (jbi km k0 jd4 c (hne' km))
          · dsimp [D'']; split_ifs
            · exact one_ne_zero
            · exact mul_ne_zero (hne' k0) (hne' km)
            · exact hne' k
          · have hk0 : k ≠ k0 := fun h => by subst h; simp [k0] at hk; omega
            rcases eq_or_lt_of_le hk with heq | hlt
            · have : k = km := Fin.ext heq.symm; simp [D'', this]
            · have hkm : k ≠ km := fun h => by subst h; simp [km] at hlt
              simp [D'', hkm, hk0, hall' k (by omega)]
    exact hind d D hne hD fun k hk => absurd k.2 (not_lt_of_ge hk)
  exact Matrix.diagonal_transvection_induction P M
    (fun D hD => jkk D (by rwa [det_diagonal, hM] at hD))
    (fun tr => ja0 tr.i tr.j tr.hij tr.c) kr

private theorem z6 {d : ℕ} (hd : 3 ≤ d) {t : ℝ} (ht : t ≠ 0) :
    IsZariskiDense (ww hd t : Set (GLd d)) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩; let Γ := ww hd t
  let ev : Matd d → MPol d →+* ℝ := fun M => MvPolynomial.eval (fun ij => M ij.1 ij.2)
  let Iz : Set (MPol d) := {q | ∀ γ ∈ Γ, ev (γ : Matd d) q = 0}
  let H : Set (Matd d) := {M | ∀ q ∈ Iz, ev M q = 0}
  have jab : IsClosed H := by
    have : H = ⋂ q ∈ Iz, (fun M : Matd d => ev M q) ⁻¹' {0} := by ext M; simp [H]
    rw [this]; refine isClosed_biInter fun q _ => isClosed_singleton.preimage ?_
    have jez : ∀ q' : MPol d, Continuous fun M : Matd d =>
          MvPolynomial.eval (fun ij : Fin d × Fin d => M ij.1 ij.2) q' := by
      intro q'
      induction q' using MvPolynomial.induction_on with
      | C _ => simpa using (continuous_const : Continuous fun _ : Matd d => _)
      | add _ _ h1 h2 =>
        simp only [map_add]; exact h1.add h2
      | mul_X _ ij h1 =>
        have jcg : Continuous fun M : Matd d => M ij.1 ij.2 :=
          (continuous_apply ij.2).comp (continuous_apply ij.1)
        simp only [map_mul, eval_X]; exact h1.mul jcg
    exact jez q
  have hΓ_sub : ∀ γ ∈ Γ, (γ : Matd d) ∈ H := fun γ hγ q hq => hq γ hγ
  have jci : (1 : Matd d) ∈ H := hΓ_sub 1 Γ.one_mem
  have Jc : ∀ {A B}, A ∈ H → B ∈ H → A * B ∈ H := by
    intro A B hA hB q hq
    let rL : Matd d → MPol d := fun C => aeval (fun ij : Fin d × Fin d =>
        ∑ k : Fin d, MvPolynomial.C (C ij.1 k) * MvPolynomial.X (k, ij.2)) q
    have jnb : ∀ C D : Matd d, ev D (rL C) = ev (C * D) q := fun C D => by
      have h : (aeval fun ij : Fin d × Fin d => D ij.1 ij.2).comp (aeval fun ij : Fin d × Fin d =>
            ∑ k : Fin d, MvPolynomial.C (C ij.1 k) * MvPolynomial.X (k, ij.2)) =
          (aeval fun ij : Fin d × Fin d => (C * D) ij.1 ij.2) :=
        MvPolynomial.algHom_ext fun ij => by simp [Matrix.mul_apply]
      exact AlgHom.congr_fun h q
    let rR : MPol d := aeval (fun ij : Fin d × Fin d =>
        ∑ k : Fin d, MvPolynomial.X (ij.1, k) * MvPolynomial.C (B k ij.2)) q
    have jfn : ∀ C : Matd d, ev C rR = ev (C * B) q := fun C => by
      have h : (aeval fun ij : Fin d × Fin d => C ij.1 ij.2).comp (aeval fun ij : Fin d × Fin d =>
            ∑ k : Fin d, MvPolynomial.X (ij.1, k) * MvPolynomial.C (B k ij.2)) =
          (aeval fun ij : Fin d × Fin d => (C * B) ij.1 ij.2) :=
        MvPolynomial.algHom_ext fun ij => by simp [Matrix.mul_apply]
      exact AlgHom.congr_fun h q
    have joj : rR ∈ Iz := fun γ hγ => (jfn γ).trans ((jnb γ B).symm.trans
      (hB (rL γ) fun δ hδ => (jnb γ δ).trans (hq (γ * δ) (Γ.mul_mem hγ hδ))))
    exact (jfn A).symm.trans (hA rR joj)
  let lieH : Set (Matd d) := {X | ∀ r : ℝ, mexp (r • X) ∈ H}
  have jf6 : ∀ {F : ℕ → Matd d} {X : Matd d},
      Tendsto F atTop (nhds X) → (∀ m, F m ∈ lieH) → X ∈ lieH := by
    intro F X hFX hFm r
    have jfw : Tendsto (fun m => ‖r • F m - r • X‖) atTop (nhds 0) := by
      have jq : ∀ m i j, (r • F m - r • X) i j = r * (F m i j - X i j) :=
        fun _ _ _ => by simp [mul_sub]
      rw [tendsto_atTop]; intro ε hε; let δ := ε / (2 * ((|r| + 1) * (d : ℝ)))
      have hδ : 0 < δ := by positivity
      have hent : ∀ i j : Fin d, ∀ᶠ m in atTop, |F m i j - X i j| < δ := fun i j => by
        have hc : Tendsto (fun m => F m i j) atTop (nhds (X i j)) :=
          tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hFX i) j
        exact (Metric.tendsto_nhds.mp hc δ hδ).mono fun m hm => by simpa [Real.dist_eq] using hm
      have Jl : ∀ᶠ m in atTop, ∀ i j : Fin d, |F m i j - X i j| < δ :=
        Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hent i j
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp Jl
      refine ⟨N, fun m hm => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      have jjs : ∀ i : Fin d, ∑ j : Fin d, ‖(r • F m - r • X) i j‖₊ ≤
          ⟨(|r| + 1) * (d : ℝ) * δ, by positivity⟩ := fun i => by
        apply NNReal.coe_le_coe.mp
        have hcs : ((∑ j : Fin d, ‖(r • F m - r • X) i j‖₊ : NNReal) : ℝ) =
            ∑ j : Fin d, |(r • F m - r • X) i j| := by
          rw [NNReal.coe_sum]; rfl
        rw [hcs]; change (∑ j : Fin d, |(r • F m - r • X) i j|) ≤ (|r| + 1) * (d : ℝ) * δ
        calc ∑ j : Fin d, |(r • F m - r • X) i j|
            ≤ ∑ _j : Fin d, (|r| + 1) * δ := sum_le_sum fun j _ => by
              rw [jq, abs_mul]
              exact mul_le_mul (by linarith [abs_nonneg r]) (le_of_lt (hN m hm i j))
                (abs_nonneg _) (by positivity)
          _ = (|r| + 1) * (d : ℝ) * δ := by simp [mul_comm (d : ℝ), mul_assoc]
      have hle : ‖r • F m - r • X‖ ≤ (|r| + 1) * (d : ℝ) * δ := by
        have hnn : ‖r • F m - r • X‖₊ ≤ ⟨(|r| + 1) * (d : ℝ) * δ, by positivity⟩ := by
          rw [Matrix.linfty_opNNNorm_def]; exact Finset.sup_le fun i _ => jjs i
        exact_mod_cast hnn
      have jlx : (|r| + 1) * (d : ℝ) * δ = ε / 2 := by dsimp [δ]; field_simp
      linarith
    have kc : Tendsto (fun m => mexp (r • F m))
        atTop (nhds (mexp (r • X))) := by
      apply z3; intro ε hε; let R : ℝ := ‖r • X‖ + 1
      have hR : 0 < R := by dsimp [R]; linarith [norm_nonneg (r • X)]
      let δ := min 1 (ε / (2 * exp R)); have hδ : 0 < δ := by positivity
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp jfw) δ hδ
      refine ⟨N, fun m hm => ?_⟩
      have jex : ‖r • F m - r • X‖ < δ := by
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hN m hm
      have jjv : ‖r • F m‖ ≤ R := by
        have h1 : ‖r • F m‖ ≤ ‖r • F m - r • X‖ + ‖r • X‖ := by
          simpa using norm_add_le (r • F m - r • X) (r • X)
        have h2 : δ ≤ 1 := min_le_left _ _; dsimp [R]; linarith
      have jnf : ‖r • X‖ ≤ R := by dsimp [R]; linarith
      let tA : ℕ → Matd d := fun k => (k.factorial : ℝ)⁻¹ • (r • F m) ^ k
      let tB : ℕ → Matd d := fun k => (k.factorial : ℝ)⁻¹ • (r • X) ^ k
      have hsA : Summable tA := Summable.of_norm
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
          dsimp [tA]; rw [norm_smul, norm_of_nonneg (by positivity), div_eq_inv_mul]
          rcases eq_or_ne k 0 with rfl | hk
          · simp
          · exact mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.pos_of_ne_zero hk))
              (by positivity))
          (Real.summable_pow_div_factorial ‖r • F m‖))
      have hsB : Summable tB := Summable.of_norm
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
          dsimp [tB]; rw [norm_smul, norm_of_nonneg (by positivity), div_eq_inv_mul]
          rcases eq_or_ne k 0 with rfl | hk
          · simp
          · exact mul_le_mul_of_nonneg_left (norm_pow_le' _ (Nat.pos_of_ne_zero hk))
              (by positivity))
          (Real.summable_pow_div_factorial ‖r • X‖))
      have hbd : ∀ k : ℕ, ‖tA (k + 1) - tB (k + 1)‖ ≤
          (R ^ k / (k.factorial : ℝ)) * ‖r • F m - r • X‖ := fun k => by
        dsimp [tA, tB]; rw [← smul_sub, norm_smul, norm_of_nonneg (by positivity)]
        have hp := Pr (r • F m) (r • X) (le_of_lt hR) jjv jnf (k + 1)
        simp only [Nat.add_sub_cancel] at hp
        calc (((k + 1).factorial : ℝ)⁻¹) * ‖(r • F m) ^ (k + 1) - (r • X) ^ (k + 1)‖
            ≤ (((k + 1).factorial : ℝ)⁻¹) * (((k + 1 : ℕ) : ℝ) * R ^ k * ‖r • F m - r • X‖) :=
              mul_le_mul_of_nonneg_left hp (by positivity)
          _ = (R ^ k / (k.factorial : ℝ)) * ‖r • F m - r • X‖ := by
              rw [Nat.factorial_succ, Nat.cast_mul]; field_simp
      have hsD : Summable fun k : ℕ => ‖tA (k + 1) - tB (k + 1)‖ :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd
          ((Real.summable_pow_div_factorial R).mul_right _)
      have Jf : mexp (r • F m) - mexp (r • X) = ∑' k : ℕ, (tA (k + 1) - tB (k + 1)) := by
        dsimp only [mexp]; rw [exp_eq_tsum (𝕂 := ℝ)]
        change (∑' k, tA k) - (∑' k, tB k) = _; rw [← Summable.tsum_sub hsA hsB]
        have hsp := (hsA.sub hsB).sum_add_tsum_nat_add 1
        simp only [sum_range_one, tA, tB, pow_zero, sub_self, zero_add] at hsp; exact hsp.symm
      rw [Jf]
      calc ‖∑' k : ℕ, (tA (k + 1) - tB (k + 1))‖
          ≤ ∑' k : ℕ, ‖tA (k + 1) - tB (k + 1)‖ := norm_tsum_le_tsum_norm hsD
        _ ≤ ∑' k : ℕ, (R ^ k / (k.factorial : ℝ)) * ‖r • F m - r • X‖ :=
            hsD.tsum_le_tsum hbd ((Real.summable_pow_div_factorial R).mul_right _)
        _ = exp R * ‖r • F m - r • X‖ := by
            rw [tsum_mul_right, Real.exp_eq_exp_ℝ, exp_eq_tsum (𝕂 := ℝ)]
            exact congrArg (· * ‖r • F m - r • X‖) (tsum_congr fun k => by simp [div_eq_inv_mul])
        _ < exp R * (ε / (2 * exp R)) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le jex (min_le_right _ _)) (exp_pos R)
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
    exact jab.mem_of_tendsto kc (Filter.Eventually.of_forall fun m => hFm m r)
  have Jg : ∀ (c : ℝ) {X}, X ∈ lieH → c • X ∈ lieH := fun c {X} hX r => by
    rw [smul_smul]; exact hX (r * c)
  have je9 : ∀ {X Y}, X ∈ lieH → Y ∈ lieH → X + Y ∈ lieH := by
    intro X Y hX hY r
    have k7 : ∀ {A}, A ∈ H → ∀ n : ℕ, A ^ n ∈ H := by
      intro A hA n; induction n with
      | zero => simpa using jci
      | succ n ih => rw [pow_succ]; exact Jc ih hA
    have kl : ∀ n : ℕ, (mexp ((n : ℝ)⁻¹ • (r • X)) * mexp ((n : ℝ)⁻¹ • (r • Y))) ^ n ∈ H := fun n =>
      k7 (Jc (by rw [smul_smul]; exact hX _) (by rw [smul_smul]; exact hY _)) n
    rw [smul_add]
    exact jab.mem_of_tendsto (Zf (by omega) (r • X) (r • Y)) (Filter.Eventually.of_forall kl)
  have jbc : ∀ {X Y}, X ∈ lieH → Y ∈ lieH → X - Y ∈ lieH := fun hX hY => by
    rw [sub_eq_add_neg, show ∀ Z : Matd d, -Z = (-1 : ℝ) • Z from fun _ => (neg_one_smul ℝ _).symm]
    exact je9 hX (Jg (-1) hY)
  have jan : ∀ {X Y}, X ∈ lieH → Y ∈ lieH → X * Y - Y * X ∈ lieH := by
    intro X Y hX hY
    have jog : ∀ s : ℝ, mexp (s • X) * Y * mexp (-(s • X)) ∈ lieH := by
      intro s r
      let u : (Matd d)ˣ := ⟨mexp (s • X), mexp ((-s) • X), (NormedSpace.exp_add_of_commute
            (((Commute.refl X).smul_left s).smul_right (-s))).symm.trans
            (by rw [← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]),
          (NormedSpace.exp_add_of_commute
            (((Commute.refl X).smul_left (-s)).smul_right s)).symm.trans
            (by rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero])⟩
      have heq : mexp (r • (mexp (s • X) * Y * mexp (-(s • X)))) =
          mexp (s • X) * mexp (r • Y) * mexp (-(s • X)) := by
        have hns : -(s • X) = (-s) • X := (neg_smul s X).symm; rw [hns]
        have h1 : r • (mexp (s • X) * Y * mexp ((-s) • X)) =
            u.1 * (r • Y) * (u⁻¹ : (Matd d)ˣ).1 := by simp [u]
        have h2 : mexp (u.1 * (r • Y) * (u⁻¹ : (Matd d)ˣ).1) =
            u.1 * mexp (r • Y) * (u⁻¹ : (Matd d)ˣ).1 :=
          Matrix.exp_units_conj u (r • Y)
        exact (congrArg mexp h1).trans (by simpa [u] using h2)
      rw [heq]; exact Jc (Jc (hX s) (hY r)) (by rw [← neg_smul]; exact hX (-s))
    exact jf6 (Wh (by omega) X Y)
      (fun m => Jg ((m + 1 : ℕ) : ℝ) (jbc (jog (((m + 1 : ℕ) : ℝ)⁻¹)) hY))
  let L := pe d
  have j5 : 0 < L := by
    dsimp only [L]; unfold pe
    have h1 : (1 : ℝ) < 4 * (d : ℝ) := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have Kj : 0 < log (4 * (d : ℝ)) := log_pos h1
    positivity
  let β : Fin d → ℝ := fun i => t + L * (pj d i : ℝ)
  let DA : Matd d := diagonal β
  have jht : DA ∈ lieH := by
    intro r q hq
    have kc : ∀ s : ℝ, mexp (s • DA) = diagonal fun i => exp (s * β i) := fun s => by
      have : s • DA = diagonal fun i => s * β i := by
        ext i j; by_cases h : i = j
        · subst h; simp [DA]
        · simp [DA, diagonal_apply_ne _ h]
      dsimp only [mexp]; rw [this, Matrix.exp_diagonal]; congr 1; ext i; simp [Real.exp_eq_exp_ℝ]
    rw [kc r, ← mul_one (diagonal fun i => exp (r * β i))]; refine Qa β q 1 (fun m => ?_) r
    rw [mul_one]
    have k7 : ((Zy hd t ^ m : GLd d) : Matd d) = diagonal fun i => exp ((m : ℝ) * β i) := by
      have h1 : ((Zy hd t : GLd d) : Matd d) = diagonal fun i => exp (β i) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [Zy, expScaleGL, zq, β, exp_add, L]
        · simp [Zy, expScaleGL, zq, diagonal_apply_ne _ hij, one_apply_ne hij]
      rw [Units.val_pow_eq_pow_val, h1, Matrix.diagonal_pow]
      congr 1; ext i; simp [Pi.pow_apply, ← exp_nat_mul]
    rw [← k7]; exact hq _ (Γ.pow_mem (subset_closure (by simp)) m)
  let U := px d; have hU1 : U * U.transpose = 1 := q2 (by omega)
  have hU2 : U.transpose * U = 1 := q3 (by omega); let DB : Matd d := U * DA * U.transpose
  have jh9 : DB ∈ lieH := by
    intro r q hq
    have hsm : r • DB = U * (r • DA) * U.transpose := by simp [DB]
    rw [hsm, Ww hU1 hU2]
    have kc : ∀ s : ℝ, mexp (s • DA) = diagonal fun i => exp (s * β i) := fun s => by
      have : s • DA = diagonal fun i => s * β i := by ext i j; by_cases h : i = j <;> simp [DA, h]
      dsimp only [mexp]; rw [this, Matrix.exp_diagonal]; congr 1; ext i; simp [Real.exp_eq_exp_ℝ]
    let qU : MPol d := aeval (fun ij : Fin d × Fin d =>
        ∑ k : Fin d, MvPolynomial.C (U ij.1 k) * MvPolynomial.X (k, ij.2)) q
    have jnr : ∀ M : Matd d, ev M qU = ev (U * M) q := fun M => by
      have h : (aeval fun ij : Fin d × Fin d => M ij.1 ij.2).comp (aeval fun ij : Fin d × Fin d =>
            ∑ k : Fin d, MvPolynomial.C (U ij.1 k) * MvPolynomial.X (k, ij.2)) =
          (aeval fun ij : Fin d × Fin d => (U * M) ij.1 ij.2) :=
        MvPolynomial.algHom_ext fun ij => by simp [Matrix.mul_apply]
      exact AlgHom.congr_fun h q
    rw [kc r, mul_assoc, ← jnr]; refine Qa β qU U.transpose (fun m => ?_) r
    rw [jnr, ← mul_assoc]
    have k7 : ((Z6 hd t ^ m : GLd d) : Matd d) =
        U * diagonal (fun i => exp ((m : ℝ) * β i)) * U.transpose := by
      have h1 : ((Z6 hd t : GLd d) : Matd d) = U * diagonal (fun i => exp (β i)) * U.transpose := by
        have hglB : ((Z6 hd t : GLd d) : Matd d) = exp t • (U * zq d * U.transpose) := by
          simp [Z6, expScaleGL, Za, U]
        have hsc : exp t • zq d = diagonal (fun i => exp (β i)) := by
          ext i j; by_cases hij : i = j
          · subst hij; simp [zq, β, exp_add, L]
          · simp [zq, diagonal_apply_ne _ hij]
        rw [hglB, ← hsc]; ext a b
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, mul_sum,
          sum_mul, transpose_apply]
        refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
      rw [Units.val_pow_eq_pow_val, h1]
      induction m with
      | zero =>
        simp only [pow_zero, Nat.cast_zero, zero_mul, exp_zero]
        have : diagonal (fun _ : Fin d => (1 : ℝ)) = 1 := Matrix.diagonal_one
        rw [this, mul_one, hU1]
      | succ m ih =>
        rw [pow_succ, ih]
        have k9 : (U * diagonal (fun i => exp ((m : ℝ) * β i)) * U.transpose) *
            (U * diagonal (fun i => exp (β i)) * U.transpose) =
            U * (diagonal (fun i => exp ((m : ℝ) * β i)) *
              diagonal (fun i => exp (β i))) * U.transpose := by
          simp only [Matrix.mul_assoc]
          congr 2; rw [← Matrix.mul_assoc U.transpose, hU2, Matrix.one_mul]
        rw [k9, diagonal_mul_diagonal]
        have jfq : (fun i : Fin d => exp ((m : ℝ) * β i) * exp (β i)) =
            (fun i : Fin d => exp (((m + 1 : ℕ) : ℝ) * β i)) := by
          ext i; rw [← exp_add]; congr 1; push_cast; ring
        rw [jfq]
    rw [← k7]; exact hq _ (Γ.pow_mem (subset_closure (by simp)) m)
  have jaa : ∀ (X : Matd d) (c : ℝ) (i j : Fin d),
      (DA * X - X * DA - c • X) i j = (L * ((pj d i : ℝ) - (pj d j : ℝ)) - c) * X i j := by
    intro X c i j
    simp only [DA, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, smul_eq_mul, β]
    ring
  have jda : ∀ {X}, X ∈ lieH → ∀ c : ℝ, DA * X - X * DA - c • X ∈ lieH :=
    fun hX c => jbc (jan jht hX) (Jg c hX)
  have jbl : ∀ (i0 j0 : Fin d), i0 ≠ j0 → Matrix.single i0 j0 (1 : ℝ) ∈ lieH := by
    intro i0 j0 hij0; let wt : Fin d × Fin d → ℝ := fun p => L * ((pj d p.1 : ℝ) - (pj d p.2 : ℝ))
    let S : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 ≠ p.2 ∧ p ≠ (i0, j0)
    let applyList : List (Fin d × Fin d) → Matd d → Matd d := fun l X =>
      l.foldr (fun p Y => DA * Y - Y * DA - wt p • Y) X
    have jen : ∀ l : List (Fin d × Fin d), ∀ {X}, X ∈ lieH → applyList l X ∈ lieH := by
      intro l; induction l with
      | nil => intro X hX; exact hX
      | cons p l ih => intro X hX; exact jda (ih hX) (wt p)
    have jcl : ∀ (l : List (Fin d × Fin d)) (X : Matd d) (i j : Fin d),
        applyList l X i j = (l.map fun p => wt (i, j) - wt p).prod * X i j := by
      intro l X i j; induction l with
      | nil => simp [applyList]
      | cons p l ih =>
        simp only [applyList, List.foldr_cons, jaa, ih, List.map_cons, List.prod_cons, wt]; ring
    let Y0 := DA * DB - DB * DA - (0 : ℝ) • DB; let Z := applyList S.toList Y0
    have jjp : Z ∈ lieH := jen S.toList (jda jh9 0)
    have ji3 : DB i0 j0 ≠ 0 := by
      have jap : DA = t • (1 : Matd d) + L • diagonal (fun i => (pj d i : ℝ)) := by
        ext a b; by_cases h : a = b <;> simp [DA, β, h]
      have jld : DB = t • (1 : Matd d) +
          L • (U * diagonal (fun i => (pj d i : ℝ)) * U.transpose) := by
        simp [DB, jap, mul_add, add_mul, hU1]
      rw [jld]
      simp only [Matrix.add_apply, Matrix.smul_apply, one_apply_ne hij0, smul_eq_mul,
        mul_zero, zero_add]
      rw [P4 (by omega) _
        (by exact_mod_cast Qo hd) hij0]
      have jgu : (pj d i0 : ℝ) + (pj d j0 : ℝ) ≠ 0 := by exact_mod_cast Ze hd hij0
      have jnc : (d : ℝ) ≠ 0 := by positivity
      exact mul_ne_zero (ne_of_gt j5)
        (mul_ne_zero (neg_ne_zero.mpr (div_ne_zero (by norm_num) jnc)) jgu)
    let coeff : ℝ := (S.toList.map fun p => wt (i0, j0) - wt p).prod * (wt (i0, j0) * DB i0 j0)
    have jm3 : Z = coeff • Matrix.single i0 j0 (1 : ℝ) := by
      ext i j; have hY0 : Y0 i j = (L * ((pj d i : ℝ) - (pj d j : ℝ)) - 0) * DB i j := jaa DB 0 i j
      change applyList S.toList Y0 i j = _; rw [jcl, hY0]
      simp only [sub_zero, Matrix.smul_apply, single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      by_cases hij_eq : i0 = i ∧ j0 = j
      · rcases hij_eq with ⟨rfl, rfl⟩; simp [coeff, wt]
      · rw [if_neg hij_eq]
        by_cases hij : i = j
        · subst hij; simp [wt]
        · have hpS : (i, j) ∈ S.toList := Finset.mem_toList.mpr
            (Finset.mem_filter.mpr ⟨mem_univ _, hij, fun h =>
              hij_eq ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩⟩)
          have jlh : (S.toList.map fun p => wt (i, j) - wt p).prod = 0 :=
            List.prod_eq_zero (List.mem_map.mpr ⟨(i, j), hpS, sub_self _⟩)
          simp [jlh]
    have hwt0 : wt (i0, j0) ≠ 0 := by
      refine mul_ne_zero (ne_of_gt j5) (sub_ne_zero.mpr fun h => ?_)
      have h' : pj d i0 = pj d j0 := by exact_mod_cast h
      rcases lt_or_gt_of_ne hij0 with hlt | hgt
      · linarith [q5 hd hlt]
      · linarith [q5 hd hgt]
    have jfz : (S.toList.map fun p => wt (i0, j0) - wt p).prod ≠ 0 := by
      intro h0; obtain ⟨p, hp, hp0⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp h0)
      have hpS := Finset.mem_filter.mp (Finset.mem_toList.mp hp)
      have kf : pj d i0 - pj d j0 = pj d p.1 - pj d p.2 := by
        have : (pj d i0 : ℝ) - (pj d j0 : ℝ) = (pj d p.1 : ℝ) - (pj d p.2 : ℝ) :=
          mul_left_cancel₀ (ne_of_gt j5) (sub_eq_zero.mp hp0)
        exact_mod_cast this
      obtain ⟨h1, h2⟩ := Zs hd hij0 hpS.2.1 kf
      exact hpS.2.2 (Prod.ext h1.symm h2.symm)
    have jdv : coeff ≠ 0 := mul_ne_zero jfz (mul_ne_zero hwt0 ji3); have := Jg coeff⁻¹ jjp
    rwa [jm3, smul_smul, inv_mul_cancel₀ jdv, one_smul] at this
  have hSL : ∀ M : Matd d, M.det = 1 → M ∈ H :=
    Qy hd (· ∈ H) jci (fun _ _ => Jc) fun i j hij c => by rw [← Wi hij c]; exact jbl i j hij c
  have jgj : ∀ m : ℕ, exp ((m : ℝ) * t) • (1 : Matd d) ∈ H := by
    intro m
    have h1 : exp t • (1 : Matd d) ∈ H := by
      have jm4 : diagonal (fun i => exp (-(L * (pj d i : ℝ)))) ∈ H := by
        apply hSL; rw [det_diagonal, ← Real.exp_sum, Finset.sum_neg_distrib, ← mul_sum]
        have : ∑ i : Fin d, (pj d i : ℝ) = 0 := by exact_mod_cast Qo hd
        rw [this, mul_zero, neg_zero, exp_zero]
      have jar : ((Zy hd t : GLd d) : Matd d) * diagonal (fun i => exp (-(L * (pj d i : ℝ)))) =
          exp t • (1 : Matd d) := by
        have hglA : ((Zy hd t : GLd d) : Matd d) = exp t • zq d := by simp [Zy, expScaleGL]
        rw [hglA, smul_mul_assoc, zq, diagonal_mul_diagonal]; congr 1; ext i j; by_cases h : i = j
        · subst h; simp [← exp_add, L]
        · simp [diagonal_apply_ne _ h, one_apply_ne h]
      rw [← jar]; exact Jc (hΓ_sub _ (subset_closure (by simp))) jm4
    induction m with
    | zero => simpa using jci
    | succ m ih =>
      have : exp (((m + 1 : ℕ) : ℝ) * t) • (1 : Matd d) = (exp ((m : ℝ) * t) • (1 : Matd d)) *
            (exp t • (1 : Matd d)) := by
        rw [smul_mul_smul, mul_one, ← exp_add]; congr 2; push_cast; ring
      rw [this]; exact Jc ih h1
  have jj4 : ∀ M : Matd d, 0 < M.det → M ∈ H := by
    intro M hMpos q hq; let r0 : ℝ := M.det ^ ((d : ℝ)⁻¹)
    have jhx : 0 < r0 := rpow_pos_of_pos hMpos _
    have jgz : r0 ^ d = M.det := by
      dsimp [r0]; rw [← rpow_natCast, ← rpow_mul (le_of_lt hMpos),
        inv_mul_cancel₀ (by positivity), rpow_one]
    let M0 : Matd d := r0⁻¹ • M
    have jhm : M0.det = 1 := by
      rw [Matrix.det_smul, Fintype.card_fin, inv_pow, jgz, inv_mul_cancel₀ (ne_of_gt hMpos)]
    let P1 : Polynomial ℝ := aeval
      (fun ij : Fin d × Fin d => Polynomial.C (M0 ij.1 ij.2) * Polynomial.X) q
    have jih : ∀ x : ℝ, P1.eval x = ev (x • M0) q := fun x => by
      have jg8 : (evalRingHom x).comp (aeval (fun ij : Fin d × Fin d =>
            Polynomial.C (M0 ij.1 ij.2) * Polynomial.X)).toRingHom =
          ev (x • M0) := by
        apply ringHom_ext
        · intro a
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            coe_evalRingHom, ev, eval_C, aeval_def,
            eval₂_C, Polynomial.algebraMap_eq, Polynomial.eval_C]
        · intro ij
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            coe_evalRingHom, ev, eval_X, aeval_X,
            eval_mul, Polynomial.eval_C, Polynomial.eval_X, Matrix.smul_apply,
            smul_eq_mul, mul_comm]
      exact RingHom.congr_fun jg8 q
    have jit : ∀ m : ℕ, P1.eval (exp ((m : ℝ) * t)) = 0 := by
      intro m; rw [jih]
      have : exp ((m : ℝ) * t) • M0 = (exp ((m : ℝ) * t) • (1 : Matd d)) * M0 := by simp
      rw [this]; exact Jc (jgj m) (hSL M0 jhm) q hq
    have hinj : Injective (fun m : ℕ => exp ((m : ℝ) * t)) := fun a b hab =>
      Nat.cast_injective (mul_right_cancel₀ ht (Real.exp_injective hab))
    have jga : P1 = 0 := Polynomial.eq_zero_of_infinite_isRoot P1
      ((Set.infinite_range_of_injective hinj).mono (by rintro _ ⟨m, rfl⟩; exact jit m))
    have : r0 • M0 = M := by simp [M0, smul_smul, mul_inv_cancel₀ (ne_of_gt jhx)]
    rw [← this, ← jih r0, jga, eval_zero]
  intro p hp g; have hpI : p ∈ Iz := hp
  let M : Matd d := (g : Matd d) - 1
  let P2 : Polynomial ℝ := aeval (fun ij : Fin d × Fin d => Polynomial.C ((1 : Matd d) ij.1 ij.2) +
      Polynomial.C (M ij.1 ij.2) * Polynomial.X) p
  have jie : ∀ x : ℝ, P2.eval x = ev (1 + x • M) p := fun x => by
    have jg8 : (evalRingHom x).comp (aeval (fun ij : Fin d × Fin d =>
          Polynomial.C ((1 : Matd d) ij.1 ij.2) +
          Polynomial.C (M ij.1 ij.2) * Polynomial.X)).toRingHom =
        ev (1 + x • M) := by
      apply ringHom_ext
      · intro a
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          coe_evalRingHom, ev, eval_C, aeval_def,
          eval₂_C, Polynomial.algebraMap_eq, Polynomial.eval_C]
      · intro ij
        simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          coe_evalRingHom, ev, eval_X, aeval_X,
          eval_add, eval_mul, Polynomial.eval_C, Polynomial.eval_X,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
    exact RingHom.congr_fun jg8 p
  have jdn : Continuous (fun x : ℝ => (1 + x • M).det) :=
    Continuous.matrix_det (continuous_const.add (continuous_id.smul continuous_const))
  have jni : ((1 : Matd d) + (0 : ℝ) • M).det = 1 := by simp
  obtain ⟨δ, hδ, jms⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.preimage jdn) 0
    (by change (0 : ℝ) < ((1 : Matd d) + (0 : ℝ) • M).det
        rw [jni]; exact zero_lt_one)
  have jo8 : Injective (fun m : ℕ => δ / ((m + 2 : ℕ) : ℝ)) := by
    intro a b hab; have ha : ((a + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hb : ((b + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have h1 : ((a + 2 : ℕ) : ℝ) = ((b + 2 : ℕ) : ℝ) := by
      have := (div_eq_div_iff ha hb).mp hab; nlinarith
    exact Nat.add_right_cancel (Nat.cast_injective h1)
  have jed : P2 = 0 := Polynomial.eq_zero_of_infinite_isRoot P2
    ((Set.infinite_range_of_injective jo8).mono (by
      rintro x ⟨m, rfl⟩; change P2.eval _ = 0; rw [jie]; refine jj4 _ (jms ?_) p hpI
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact div_lt_self hδ (by exact_mod_cast (show 1 < m + 2 by omega))))
  have jnh : (1 : Matd d) + (1 : ℝ) • M = (g : Matd d) := by simp [M]
  have h1 := congrArg (Polynomial.eval 1) jed; rw [jie, jnh, eval_zero] at h1; exact h1

end LieTrotter

private abbrev qf := Bool × Bool

private def pk (x : qf) : qf := (x.1, !x.2)

private theorem Z4 (x : qf) : pk (pk x) = x := by cases x with | mk a b => cases b <;> rfl

private theorem qk (x : qf) : x ≠ pk x := by cases x with | mk a b => cases b <;> simp [pk]

private theorem Zt {x y : qf} : x ≠ pk y ↔ y ≠ pk x := by
  constructor <;> intro h heq <;> apply h <;> rw [heq, Z4]

private def pg (x : qf) : ℤ := if x.2 then 1 else -1

private def pu (w : List qf) : ℤ := (w.map pg).sum

private theorem pb5 : pu [] = 0 := rfl

private theorem wn (x : qf) (w : List qf) :
    pu (x :: w) = pg x + pu w := by
  simp [pu]

private theorem Qq (w : List qf) : pu w.reverse = pu w := by simp [pu]

private theorem Qi : ∀ (w : List qf), Even w.length → Even (pu w)
  | [], _ => ⟨0, rfl⟩
  | [_], h => by simp at h
  | x :: y :: rest, h => by
    have jfa : Even rest.length := by
      simp only [List.length_cons] at h; obtain ⟨k, hk⟩ := h
      exact ⟨k - 1, by omega⟩
    have hxy : Even (pg x + pg y) := by
      rcases x with ⟨_, bx⟩; rcases y with ⟨_, by'⟩
      cases bx <;> cases by' <;> simp [pg]
    rw [wn, wn, ← add_assoc]; exact hxy.add (Qi rest jfa)

private def zf (y : qf) : List qf → Prop
  | [] => True
  | x :: rest => x ≠ pk y ∧ zf x rest

private instance Wx : ∀ (y : qf) (w : List qf), Decidable (zf y w)
  | _, [] => isTrue trivial
  | y, x :: rest =>
    letI := Wx x rest
    inferInstanceAs (Decidable (x ≠ pk y ∧ zf x rest))

private def Wj : List qf → Prop
  | [] => True
  | x :: rest => zf x rest

private theorem Pm : ∀ {y : qf} {w : List qf}, zf y w → Wj w
  | _, [], _ => trivial
  | _, _ :: _, h => h.2

private theorem Wy : ∀ {w₁ w₂ : List qf} {y : qf}, zf y (w₁ ++ w₂) ↔ zf y w₁ ∧ zf (w₁.getLastD y) w₂
  | [], _, _ => by simp [zf]
  | x :: rest, w₂, y => by
    simp only [List.cons_append, zf, List.getLastD_cons]; rw [Wy]; exact and_assoc.symm

private theorem Ps : ∀ {w : List qf}, Wj w → Wj w.reverse
  | [], _ => trivial
  | [x], _ => trivial
  | x :: y :: rest, h => by
    have hyx : x ≠ pk y := Zt.mp h.1; have je1 : Wj (y :: rest).reverse := Ps h.2
    have jh2 : (y :: rest).reverse ≠ [] := by simp
    cases hr : (y :: rest).reverse with
    | nil => exact absurd hr jh2
    | cons z zs =>
      have jd5 : zs.getLastD z = y := by
        have h1 : (y :: rest).reverse.getLast (by simp) = y := by rw [List.getLast_reverse]; rfl
        have h2 : (z :: zs).getLast (by simp) = y := by simpa [hr] using h1
        rwa [← List.getLast_eq_getLastD]
      rw [hr] at je1; rw [List.reverse_cons, hr]; simp only [List.cons_append, Wj]; rw [Wy]
      refine ⟨je1, ?_⟩
      rw [jd5]; exact ⟨hyx, trivial⟩

private theorem Zk (f : FreeGroup Bool) : Wj f.toWord := by
  have hno : ∀ (L₁ L₂ : List qf), f.toWord = L₁ ++ L₂ → Wj L₂ := by
    intro L₁ L₂
    induction L₂ generalizing L₁ with
    | nil => intro _; trivial
    | cons x rest ih =>
      intro heq
      cases rest with
      | nil => trivial
      | cons y ys =>
        refine ⟨?_, ih (L₁ ++ [x]) (by simp [heq])⟩
        intro hyx; subst hyx; rcases x with ⟨a, b⟩
        have hred : FreeGroup.reduce f.toWord = L₁ ++ (a, b) :: (a, !b) :: ys :=
          (FreeGroup.reduce_toWord f).trans heq
        exact FreeGroup.reduce.not hred
  exact hno [] f.toWord rfl

private theorem zv : ∀ {w : List qf}, Wj w → FreeGroup.reduce w = w
  | [], _ => rfl
  | [x], _ => rfl
  | x :: y :: rest, h => by
    have ih : FreeGroup.reduce (y :: rest) = y :: rest := zv h.2
    rcases x with ⟨ax, bx⟩; rcases y with ⟨ay, by'⟩
    have jo : FreeGroup.reduce ((ax, bx) :: (ay, by') :: rest) =
        if ax = ay ∧ bx = (!by') then rest else (ax, bx) :: (ay, by') :: rest := by
      change @List.rec qf (fun _ => List qf) [(ax, bx)] (fun head tail _ =>
        if ax = head.1 ∧ bx = (!head.2) then tail else (ax, bx) :: head :: tail)
        (FreeGroup.reduce ((ay, by') :: rest)) = _
      rw [ih]
    rw [jo, if_neg]; rintro ⟨rfl, rfl⟩; apply h.1
    cases by' <;> rfl

private def p0 (d : ℕ) (hd : 3 ≤ d) (x : qf) : ℤ :=
  if x.2 then pj d ⟨0, by omega⟩ else -pj d ⟨d - 1, by omega⟩

private noncomputable def wi (d : ℕ) : Matd d := diagonal fun i => exp (-(pe d * (pj d i : ℝ)))

private noncomputable def P5 (d : ℕ) : Matd d := px d * wi d * (px d).transpose

private theorem Qg (d : ℕ) : zq d * wi d = 1 := by
  rw [zq, wi, diagonal_mul_diagonal]; ext i j; by_cases h : i = j
  · subst h; simp [← exp_add]
  · simp [diagonal_apply_ne _ h, one_apply_ne h]

private theorem pb4 (d : ℕ) : wi d * zq d = 1 := mul_eq_one_comm.mpr (Qg d)

private theorem Zb {d : ℕ} (hd : 1 ≤ d) : Za d * P5 d = 1 := by
  have hU1 := q2 hd; have hU2 := q3 hd
  calc Za d * P5 d
      = px d * (zq d * ((px d).transpose * px d) * wi d) * (px d).transpose := by
        simp only [Za, P5, Matrix.mul_assoc]
    _ = 1 := by rw [hU2, mul_one, Qg, mul_one, hU1]

private noncomputable def q9 (d : ℕ) : qf → Matd d
  | (false, true) => zq d
  | (false, false) => wi d
  | (true, true) => Za d
  | (true, false) => P5 d

private noncomputable def Zl {d : ℕ} (hd : 3 ≤ d) (t : ℝ) :
    qf → GLd d
  | (false, true) => Zy hd t
  | (false, false) => (Zy hd t)⁻¹
  | (true, true) => Z6 hd t
  | (true, false) => (Z6 hd t)⁻¹

private theorem pa5 (d : ℕ) (hd : 3 ≤ d) (t : ℝ) (x : qf) : (Zl hd t x : Matd d) =
      exp (t * (pg x : ℝ)) • q9 d x := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b
  · have kr : (Zy hd t).val * (exp (-t) • wi d) = 1 := by
      have hA : (Zy hd t).val = exp t • zq d := by simp [Zy, expScaleGL]
      rw [hA, smul_mul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul, Qg]
    have kw : ((Zy hd t)⁻¹).val = exp (-t) • wi d := by
      calc ((Zy hd t)⁻¹).val
          = ((Zy hd t)⁻¹).val * ((Zy hd t).val * (exp (-t) • wi d)) := by rw [kr, mul_one]
        _ = exp (-t) • wi d := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    simpa [Zl, pg, q9] using kw
  · simp [Zl, pg, q9, Zy, expScaleGL]
  · have kr : (Z6 hd t).val * (exp (-t) • P5 d) = 1 := by
      have hB : (Z6 hd t).val = exp t • Za d := by simp [Z6, expScaleGL]
      rw [hB, smul_mul_smul, ← exp_add, add_neg_cancel, exp_zero, one_smul, Zb (by omega)]
    have kw : ((Z6 hd t)⁻¹).val = exp (-t) • P5 d := by
      calc ((Z6 hd t)⁻¹).val
          = ((Z6 hd t)⁻¹).val * ((Z6 hd t).val * (exp (-t) • P5 d)) := by rw [kr, mul_one]
        _ = exp (-t) • P5 d := by
            rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    simpa [Zl, pg, q9] using kw
  · simp [Zl, pg, q9, Z6, expScaleGL]

private noncomputable def w8 {d : ℕ} (hd : 3 ≤ d) (t : ℝ) :
    List qf → GLd d
  | [] => 1
  | x :: rest => Zl hd t x * w8 hd t rest

private noncomputable def w3 (d : ℕ) : List qf → Matd d
  | [] => 1
  | x :: rest => w3 d rest * q9 d x

private theorem Zz (d : ℕ) (w₁ w₂ : List qf) :
    w3 d (w₁ ++ w₂) = w3 d w₂ * w3 d w₁ := by
  induction w₁ with
  | nil => simp [w3]
  | cons x rest ih => simp [w3, ih, Matrix.mul_assoc]

private theorem Wo (d : ℕ) (hd : 3 ≤ d) (t : ℝ) : ∀ w : List qf, (w8 hd t w : Matd d) =
      exp (t * (pu w : ℝ)) • w3 d w.reverse
  | [] => by simp [w8, pu, w3]
  | x :: rest => by
    rw [w8, Units.val_mul, pa5, Wo d hd t rest, smul_mul_smul,
      ← exp_add, List.reverse_cons, Zz, show w3 d [x] = q9 d x from
        one_mul _, wn]
    congr 2; push_cast; ring

private theorem Wk (d : ℕ) (hd : 3 ≤ d) (t : ℝ) (w : List qf) :
    frobNorm (w8 hd t w.reverse) = exp (t * (pu w : ℝ)) * ze (w3 d w) := by
  change sqrt (q8 (w8 hd t w.reverse).val) = _; rw [Wo, List.reverse_reverse, Qq]
  have hsq : q8 (exp (t * (pu w : ℝ)) • w3 d w) = exp (t * (pu w : ℝ)) ^ 2 * q8 (w3 d w) := by
    simp only [q8, Matrix.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
  rw [hsq, Real.sqrt_mul (sq_nonneg _), sqrt_sq (le_of_lt (exp_pos _))]
  rfl

private theorem Zu (d : ℕ) (hd : 3 ≤ d) (x : qf) : (q9 d x).det = 1 := by
  rcases x with ⟨a, b⟩
  cases a <;> cases b
  · have h := congrArg Matrix.det (Qg d)
    rw [det_mul, Qf hd, one_mul, det_one] at h; exact h
  · exact Qf hd
  · have h := congrArg Matrix.det (Zb (d := d) (by omega))
    rw [det_mul, Wb hd, one_mul, det_one] at h; exact h
  · exact Wb hd

private theorem Wz (d : ℕ) (hd : 3 ≤ d) : ∀ w : List qf, (w3 d w).det = 1
  | [] => det_one
  | x :: rest => by rw [w3, det_mul, Wz d hd rest, Zu d hd x, one_mul]

private theorem pa2 (d : ℕ) (hd : 3 ≤ d) (t : ℝ) (w : List qf) : (w8 hd t w : Matd d).det =
      exp ((d : ℝ) * t * (pu w : ℝ)) := by
  rw [Wo, Matrix.det_smul, Fintype.card_fin, Wz d hd, mul_one, ← exp_nat_mul]; congr 1; ring

private noncomputable def zw {d : ℕ} (hd : 3 ≤ d) (t : ℝ) :
    FreeGroup Bool →* GLd d :=
  FreeGroup.lift fun b : Bool => if b then Z6 hd t else Zy hd t

private theorem zl (d : ℕ) (hd : 3 ≤ d) (t : ℝ) (f : FreeGroup Bool) :
    zw hd t f = w8 hd t f.toWord := by
  have hmk : ∀ L : List qf, zw hd t (FreeGroup.mk L) = w8 hd t L := by
    intro L; induction L with
    | nil => rfl
    | cons x rest ih =>
      have jx : FreeGroup.mk (x :: rest) = FreeGroup.mk [x] * FreeGroup.mk rest := rfl
      rw [jx, map_mul, ih, w8]; congr 1; rcases x with ⟨a, b⟩
      have hof : ∀ c : Bool, zw hd t (FreeGroup.mk [(c, true)]) =
          if c then Z6 hd t else Zy hd t := fun c => by
        change FreeGroup.lift _ (FreeGroup.of c) = _; simp
      have jhi : ∀ c : Bool, zw hd t (FreeGroup.mk [(c, false)]) =
          (if c then Z6 hd t else Zy hd t)⁻¹ := fun c => by
        have h1 : FreeGroup.mk [(c, false)] = (FreeGroup.mk [(c, true)])⁻¹ := rfl
        rw [h1, map_inv, hof]
      cases a <;> cases b <;> simp [hof, jhi, Zl]
  conv_lhs => rw [← FreeGroup.mk_toWord (x := f)]
  exact hmk f.toWord

private theorem Qz (d : ℕ) (hd : 3 ≤ d) (t : ℝ) : (zw hd t).range = ww hd t := by
  rw [zw, FreeGroup.range_lift_eq_closure]; congr 1; ext g
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨b, rfl⟩; cases b <;> simp
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

private theorem Qb (d : ℕ) (hd : 3 ≤ d) (t : ℝ) (w : List qf) :
    w8 hd t w ∈ ww hd t := by
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons x rest ih =>
    refine Subgroup.mul_mem _ ?_ ih
    rcases x with ⟨a, b⟩
    cases a <;> cases b
    · exact Subgroup.inv_mem _ (subset_closure (by simp))
    · exact subset_closure (by simp [Zl])
    · exact Subgroup.inv_mem _ (subset_closure (by simp))
    · exact subset_closure (by simp [Zl])

private theorem P9 {d : ℕ} (hd : 3 ≤ d) (t : ℝ) {w : List qf} (hw : pu w = 0) :
    w8 hd t w ∈ zj hd t :=
  ⟨Qb d hd t w, by rw [pa2, hw]; simp⟩

private abbrev Q5 (d : ℕ) := Fin d → ℝ

private def qc {d : ℕ} (u v : Q5 d) : ℝ := ∑ i : Fin d, u i * v i

private noncomputable def pa {d : ℕ} (u : Q5 d) : ℝ := sqrt (qc u u)

private theorem W7 {d : ℕ} (u v : Q5 d) : qc u v = qc v u := sum_congr rfl fun _ _ => mul_comm _ _

private theorem Qc {d : ℕ} (u : Q5 d) : 0 ≤ qc u u := sum_nonneg fun i _ => mul_self_nonneg (u i)

private theorem qu {d : ℕ} (u : Q5 d) : 0 ≤ pa u := Real.sqrt_nonneg _

private theorem Pt {d : ℕ} (u : Q5 d) : pa u ^ 2 = qc u u := sq_sqrt (Qc u)

private theorem Zc {d : ℕ} (u v w : Q5 d) :
    qc (u + v) w = qc u w + qc v w := by
  simp [qc, add_mul, sum_add_distrib]

private theorem P6 {d : ℕ} (u v w : Q5 d) :
    qc u (v + w) = qc u v + qc u w := by
  simp [qc, mul_add, sum_add_distrib]

private theorem Z0 {d : ℕ} (u v w : Q5 d) :
    qc (u - v) w = qc u w - qc v w := by
  simp [qc, sub_mul, sum_sub_distrib]

private theorem Pf {d : ℕ} (u v w : Q5 d) :
    qc u (v - w) = qc u v - qc u w := by
  simp [qc, mul_sub, sum_sub_distrib]

private theorem wd {d : ℕ} (c : ℝ) (u v : Q5 d) :
    qc (c • u) v = c * qc u v := by
  simp [qc, mul_assoc, mul_sum]

private theorem qx {d : ℕ} (c : ℝ) (u v : Q5 d) :
    qc u (c • v) = c * qc u v := by
  simp [qc, mul_left_comm, mul_sum]

private theorem qq {d : ℕ} (c : ℝ) (u : Q5 d) :
    pa (c • u) = |c| * pa u := by
  unfold pa; rw [wd, qx, ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

private theorem Z2 {d : ℕ} (u : Q5 d) : pa (-u) = pa u := by simpa using qq (-1 : ℝ) u

private theorem P7 {d : ℕ} (u v : Q5 d) : pa (u - v) = pa (v - u) := by rw [← neg_sub, Z2]

private theorem W0 {d : ℕ} (u v : Q5 d) : |qc u v| ≤ pa u * pa v := by
  unfold pa; rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (Qc u)]; apply sqrt_le_sqrt
  simpa [qc, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

private theorem w6 {d : ℕ} (u v : Q5 d) : pa (u + v) ≤ pa u + pa v := by
  have hsq : qc (u + v) (u + v) ≤ (pa u + pa v) ^ 2 := by
    have hcs : qc u v ≤ pa u * pa v := (le_abs_self _).trans (W0 u v)
    rw [Zc, P6, P6, W7 v u, add_sq, Pt, Pt]; linarith
  rw [← sqrt_sq (add_nonneg (qu u) (qu v))]; exact sqrt_le_sqrt hsq

private theorem Z5 {d : ℕ} (u v : Q5 d) : pa (u - v) ≤ pa u + pa v := by
  simpa [sub_eq_add_neg, Z2] using w6 u (-v)

private theorem W1 {d : ℕ} (u v w : Q5 d) :
    pa (u - w) ≤ pa (u - v) + pa (v - w) := by
  simpa using w6 (u - v) (v - w)

private theorem Pn {d : ℕ} (u v : Q5 d) :
    |pa u - pa v| ≤ pa (u - v) := by
  rw [abs_le]; constructor
  · have := w6 (v - u) u
    simp only [sub_add_cancel, P7 v u] at this; linarith
  · have := w6 (u - v) v
    simp only [sub_add_cancel] at this; linarith

private theorem Qh {d : ℕ} {u v : Q5 d} (h : qc u v = 0) :
    qc (u + v) (u + v) = qc u u + qc v v := by
  rw [Zc, P6, P6, W7 v u, h]; ring

private theorem zx {d : ℕ} {U : Matd d} (hU : U.transpose * U = 1) (u v : Q5 d) :
    qc (U.mulVec u) (U.mulVec v) = qc u v := by
  change dotProduct (U.mulVec u) (U.mulVec v) = dotProduct u v
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hU, Matrix.vecMul_one]

private theorem Q6 {d : ℕ} {U : Matd d} (hU : U.transpose * U = 1) (u : Q5 d) :
    pa (U.mulVec u) = pa u := by
  unfold pa; rw [zx hU]

private theorem Wl {d : ℕ} (M : Matd d) (v : Q5 d) :
    pa (M.mulVec v) ≤ ze M * pa v := by
  unfold pa ze; rw [← Real.sqrt_mul (Wf M)]; apply sqrt_le_sqrt
  have jjs : ∀ i : Fin d, (M.mulVec v i) ^ 2 ≤ (∑ j : Fin d, (M i j) ^ 2) * qc v v := fun i => by
      simpa [Matrix.mulVec, dotProduct, qc, sq] using
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => M i j) v
  calc qc (M.mulVec v) (M.mulVec v)
      = ∑ i : Fin d, (M.mulVec v i) ^ 2 := sum_congr rfl fun _ _ => (sq _).symm
    _ ≤ ∑ i : Fin d, (∑ j : Fin d, (M i j) ^ 2) * qc v v := sum_le_sum fun i _ => jjs i
    _ = q8 M * qc v v := (sum_mul _ _ _).symm

private theorem Qu {d : ℕ} (M : Matd d) {B : ℝ}
    (hB : 0 ≤ B) (hop : ∀ z : Q5 d, pa (M.mulVec z) ≤ B * pa z) :
    ze M ≤ sqrt (d : ℝ) * B := by
  rw [← sqrt_sq hB, ← Real.sqrt_mul (Nat.cast_nonneg d)]; apply sqrt_le_sqrt
  have hcol : ∀ j : Fin d, ∑ i : Fin d, (M i j) ^ 2 ≤ B ^ 2 := fun j => by
    let ej : Q5 d := Pi.single j 1
    have hej : pa ej = 1 := by unfold pa qc; simp [ej, Pi.single_apply]
    have hmj : M.mulVec ej = fun i => M i j := by
      ext i; simp [Matrix.mulVec, dotProduct, ej, Pi.single_apply]
    have h1 := hop ej; rw [hej, mul_one, hmj] at h1
    have h2 : pa (fun i => M i j) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (qu _) h1 2; rw [Pt] at h2
    simpa [qc, sq] using h2
  calc q8 M
      = ∑ j : Fin d, ∑ i : Fin d, (M i j) ^ 2 := Finset.sum_comm
    _ ≤ ∑ _j : Fin d, B ^ 2 := sum_le_sum fun j _ => hcol j
    _ = (d : ℝ) * B ^ 2 := by simp

private def w9 (d : ℕ) (hd : 3 ≤ d) (b : Bool) : Fin d :=
  if b then ⟨0, by omega⟩ else ⟨d - 1, by omega⟩

private noncomputable def pc {d : ℕ} (hd : 3 ≤ d) (x : qf) : Q5 d :=
  if x.1 then (px d).mulVec (Pi.single (w9 d hd x.2) 1)
  else Pi.single (w9 d hd x.2) 1

private theorem wg {d : ℕ} (hd : 3 ≤ d) (x : qf) :
    qc (pc hd x) (pc hd x) = 1 := by
  have he : ∀ i : Fin d, qc (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) = 1 := fun i => by
    simp [qc, Pi.single_apply]
  unfold pc; split_ifs
  · rw [zx (q3 (by omega)), he]
  · exact he _

private theorem zm {d : ℕ} (hd : 3 ≤ d) (x : qf) :
    pa (pc hd x) = 1 := by
  unfold pa; rw [wg hd x, sqrt_one]

private theorem Ws {d : ℕ} (hd : 3 ≤ d) {x y : qf} (hxy : x ≠ pk y) :
    1 / (d : ℝ) ≤ |qc (pc hd x) (pc hd y)| := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have kv : (0 : ℝ) < (d : ℝ) := by positivity
  have jd8 : ∀ b₁ b₂ : Bool, 1 / (d : ℝ) ≤ |px d (w9 d hd b₁) (w9 d hd b₂)| := by
    intro b₁ b₂
    have jmb : (w9 d hd b₂).1 ≠ 1 := by
      cases b₂
      · simp [w9]; omega
      · simp [w9]
    simp only [px, qt, Matrix.of_apply, jmb, ↓reduceIte, mul_one]
    by_cases heq : w9 d hd b₁ = w9 d hd b₂
    · rw [if_pos heq]
      have j3 : 1 / (d : ℝ) ≤ 1 - 2 / (d : ℝ) := by
        rw [div_le_iff₀ kv]; have : (1 - 2 / (d : ℝ)) * (d : ℝ) = (d : ℝ) - 2 := by field_simp
        linarith
      exact j3.trans (le_abs_self _)
    · rw [if_neg heq, zero_sub, abs_neg, abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt kv)
  have heU : ∀ b₁ b₂ : Bool, qc (Pi.single (w9 d hd b₁) 1)
        ((px d).mulVec (Pi.single (w9 d hd b₂) 1)) =
      px d (w9 d hd b₁) (w9 d hd b₂) := fun b₁ b₂ => by
    simp [qc, Matrix.mulVec, dotProduct, Pi.single_apply]
  rcases x with ⟨ax, bx⟩; rcases y with ⟨ay, by'⟩
  cases ax <;> cases ay
  · have jh1 : bx = by' := by cases bx <;> cases by' <;> simp [pk] at hxy ⊢
    subst jh1; rw [wg hd, abs_one]; rw [div_le_one kv]; linarith
  · simp only [pc, Bool.false_eq_true, ↓reduceIte]
    rw [heU]; exact jd8 bx by'
  · simp only [pc, Bool.false_eq_true, ↓reduceIte]
    rw [W7, heU]; exact jd8 by' bx
  · have jh1 : bx = by' := by cases bx <;> cases by' <;> simp [pk] at hxy ⊢
    subst jh1; rw [wg hd, abs_one]; rw [div_le_one kv]; linarith

private def z5 (d : ℕ) (hd : 3 ≤ d) (y : qf) : Type :=
  {v : Q5 d // qc v v = 1 ∧ pa (v - pc hd y) ≤ 1 / (2 * (d : ℝ))}

private instance Z3 (d : ℕ) (hd : 3 ≤ d) (y : qf) :
    TopologicalSpace (z5 d hd y) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

private noncomputable def qm {d : ℕ} (hd : 3 ≤ d) (y : qf) : z5 d hd y := ⟨pc hd y, wg hd y, by
    have : pa (pc hd y - pc hd y) = 0 := by simp [pa, qc]
    rw [this]; positivity⟩

private theorem pb2 {d : ℕ} (hd : 3 ≤ d) (y : qf) :
    CompactSpace (z5 d hd y) := by
  apply isCompact_iff_compactSpace.mp
  have jdw : Continuous (fun v : Q5 d => qc v v) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
  have jdx : Continuous (fun v : Q5 d => pa (v - pc hd y)) :=
    Continuous.sqrt (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).sub continuous_const).mul ((continuous_apply i).sub continuous_const))
  have jhd : IsClosed {v : Q5 d |
      qc v v = 1 ∧ pa (v - pc hd y) ≤ 1 / (2 * (d : ℝ))} :=
    (isClosed_eq jdw continuous_const).inter (isClosed_le jdx continuous_const)
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin d => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset jhd fun v hv i _ => ?_
  have hsq : (v i) ^ 2 ≤ 1 := by
    calc (v i) ^ 2 = v i * v i := sq (v i)
      _ ≤ qc v v := single_le_sum (fun k _ => mul_self_nonneg (v k)) (mem_univ i)
      _ = 1 := hv.1
  exact abs_le.mp (by simpa [Real.sqrt_sq_eq_abs] using sqrt_le_sqrt hsq)

private noncomputable def po {d : ℕ} {hd : 3 ≤ d} {y : qf} (v w : z5 d hd y) : ℝ := pa (v.1 - w.1)

private theorem p6 {d : ℕ} {hd : 3 ≤ d} {y : qf} (v w : z5 d hd y) :
    0 ≤ po v w := qu _

private theorem pb6 {d : ℕ} {hd : 3 ≤ d} {y : qf} (v : z5 d hd y) :
    po v v = 0 := by simp [po, pa, qc]

private theorem z4 {d : ℕ} {hd : 3 ≤ d} {y : qf} (v w : z5 d hd y) :
    po v w = po w v := P7 v.1 w.1

private theorem pb0 {d : ℕ} {hd : 3 ≤ d} {y : qf} (u v w : z5 d hd y) :
    po u w ≤ po u v + po v w := W1 u.1 v.1 w.1

private theorem za {d : ℕ} {hd : 3 ≤ d} {y : qf} (v w : z5 d hd y) :
    po v w ≤ 1 / (d : ℝ) := by
  calc po v w
      ≤ pa (v.1 - pc hd y) + pa (pc hd y - w.1) := W1 v.1 (pc hd y) w.1
    _ = pa (v.1 - pc hd y) + pa (w.1 - pc hd y) := by rw [P7 (pc hd y) w.1]
    _ ≤ 1 / (2 * (d : ℝ)) + 1 / (2 * (d : ℝ)) := add_le_add v.2.2 w.2.2
    _ = 1 / (d : ℝ) := by ring

private theorem wu {d : ℕ} (hd : 3 ≤ d) :
    exp (-3 * pe d) ≤ 1 / (256 * (d : ℝ) ^ 2) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h4d : (1 : ℝ) < 4 * (d : ℝ) := by linarith
  have Kj : 0 < log (4 * (d : ℝ)) := log_pos h4d
  have jes : log (256 * (d : ℝ) ^ 2) ≤ 3 * pe d := by
    have k7 : 256 * (d : ℝ) ^ 2 ≤ (4 * (d : ℝ)) ^ 4 := by
      have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ d by omega))
      calc 256 * (d : ℝ) ^ 2 = 256 * (d : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ 256 * (d : ℝ) ^ 2 * (d : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hd2 (by positivity)
        _ = (4 * (d : ℝ)) ^ 4 := by ring
    calc log (256 * (d : ℝ) ^ 2)
        ≤ log ((4 * (d : ℝ)) ^ 4) := log_le_log (by positivity) k7
      _ = 4 * log (4 * (d : ℝ)) := by rw [Real.log_pow]; norm_num
      _ ≤ 3 * (100 * (d : ℝ) * log (4 * (d : ℝ))) := by nlinarith
      _ = 3 * pe d := rfl
  rw [one_div, ← exp_log (show (0 : ℝ) < 256 * (d : ℝ) ^ 2 by positivity),
    ← exp_neg]
  exact Real.exp_le_exp.mpr (by linarith)

private noncomputable def ql (d : ℕ) (hd : 3 ≤ d) (x : qf) (v : Q5 d) : Q5 d :=
  exp (-(pe d * (p0 d hd x : ℝ))) • (q9 d x).mulVec v - (qc (pc hd x) v) • pc hd x

private theorem Zd {d : ℕ} (hd : 3 ≤ d) (x : qf) (v : Q5 d) :
    (q9 d x).mulVec v = exp (pe d * (p0 d hd x : ℝ)) •
      ((qc (pc hd x) v) • pc hd x + ql d hd x v) := by
  simp [ql, smul_smul, ← exp_add]

private theorem Q7 {d : ℕ} (hd : 3 ≤ d) (x : qf) (v w : Q5 d) :
    ql d hd x v - ql d hd x w = ql d hd x (v - w) := by
  simp only [ql, Matrix.mulVec_sub, smul_sub, Pf, sub_smul]
  abel

private theorem Qj {d : ℕ} (hd : 3 ≤ d) (x : qf) (v : Q5 d) :
    qc (pc hd x) (ql d hd x v) = 0 := by
  have ja6 : ∀ b : Bool, exp (-(pe d * (p0 d hd (false, b) : ℝ))) *
        (if b then zq d else wi d) (w9 d hd b) (w9 d hd b) = 1 := fun b => by
    cases b <;> simp [p0, w9, zq, wi, ← exp_add]
  have hU1 := q2 (d := d) (by omega); have hU2 := q3 (d := d) (by omega); unfold ql
  rw [Pf, qx, qx, wg hd x, mul_one]; rcases x with ⟨a, b⟩
  cases a
  · have hmv : qc (pc hd (false, b)) ((q9 d (false, b)).mulVec v) =
        (if b then zq d else wi d) (w9 d hd b) (w9 d hd b) * v (w9 d hd b) := by
      cases b <;> simp [pc, q9, zq, wi, qc, Matrix.mulVec_diagonal, Pi.single_apply]
    have hcv : qc (pc hd (false, b)) v = v (w9 d hd b) := by simp [pc, qc, Pi.single_apply]
    rw [hmv, hcv, ← mul_assoc, ja6 b, one_mul, sub_self]
  · let U := px d
    let D := if b then zq d else wi d; let i0 := w9 d hd b
    have hg : q9 d (true, b) = U * D * U.transpose := by cases b <;> rfl
    have hc : pc hd (true, b) = U.mulVec (Pi.single i0 1) := rfl
    have hmv : (q9 d (true, b)).mulVec v = U.mulVec (D.mulVec (U.transpose.mulVec v)) := by
      rw [hg, mulVec_mulVec, mulVec_mulVec]
    have h1 : qc (pc hd (true, b)) ((q9 d (true, b)).mulVec v) =
        D i0 i0 * (U.transpose.mulVec v i0) := by
      rw [hc, hmv, zx hU2]
      cases b <;> simp [D, zq, wi, qc, Matrix.mulVec, dotProduct, Pi.single_apply,
        Matrix.diagonal_apply]
    have h2 : qc (pc hd (true, b)) v = U.transpose.mulVec v i0 := by
      have hv : v = U.mulVec (U.transpose.mulVec v) := by rw [mulVec_mulVec, hU1, Matrix.one_mulVec]
      conv_lhs => rw [hv, hc]
      rw [zx hU2]; simp [qc, Pi.single_apply]
    have jbn : p0 d hd (true, b) = p0 d hd (false, b) := rfl
    rw [h1, h2, jbn, ← mul_assoc, ja6 b, one_mul, sub_self]

private theorem zn {d : ℕ} (hd : 3 ≤ d) (x : qf) (v : Q5 d) :
    pa (ql d hd x v) ≤ exp (-3 * pe d) * pa v := by
  have j5 : 0 < pe d := by
    unfold pe
    have h1 : (1 : ℝ) < 4 * (d : ℝ) := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have : 0 < log (4 * (d : ℝ)) := log_pos h1
    positivity
  have jai : ∀ (b : Bool) (u : Q5 d), pa (ql d hd (false, b) u) ≤ exp (-3 * pe d) * pa u := by
    intro b u; let i0 := w9 d hd b
    have jcg : ∀ i : Fin d, |ql d hd (false, b) u i| ≤ exp (-3 * pe d) * |u i| := by
      intro i; by_cases hi : i = i0
      · subst hi
        have h0 : ql d hd (false, b) u i0 = 0 := by
          have Kx := Qj hd (false, b) u; simpa [pc, qc, Pi.single_apply, i0] using Kx
        rw [h0, abs_zero]; positivity
      · have jj2 : ql d hd (false, b) u i = exp (pe d *
              ((if b then pj d i else -pj d i : ℤ) - p0 d hd (false, b) : ℝ)) *
              u i := by
          cases b
          · change exp (-(pe d * (p0 d hd (false, false) : ℝ))) * ((wi d).mulVec u i) -
              qc (pc hd (false, false)) u * pc hd (false, false) i = _
            have hc0 : pc hd (false, false) i = 0 := by
              exact Pi.single_eq_of_ne (M := fun _ : Fin d => ℝ) hi 1
            rw [wi, Matrix.mulVec_diagonal, hc0, mul_zero, sub_zero, ← mul_assoc, ← exp_add]
            congr 2; simp only [p0, Bool.false_eq_true, ↓reduceIte, Int.cast_neg]; ring
          · change exp (-(pe d * (p0 d hd (false, true) : ℝ))) * ((zq d).mulVec u i) -
              qc (pc hd (false, true)) u * pc hd (false, true) i = _
            have hc0 : pc hd (false, true) i = 0 := by
              exact Pi.single_eq_of_ne (M := fun _ : Fin d => ℝ) hi 1
            rw [zq, Matrix.mulVec_diagonal, hc0, mul_zero, sub_zero, ← mul_assoc, ← exp_add]
            congr 2; simp only [p0, ↓reduceIte]; ring
        have hgap : ((if b then pj d i else -pj d i : ℤ) : ℝ) - (p0 d hd (false, b) : ℝ) ≤ -3 := by
          cases b
          · have hne : i.1 ≠ d - 1 := fun h => hi (Fin.ext h)
            have hg : (-(pj d i) : ℝ) ≤ (-(pj d ⟨d - 1, by omega⟩) : ℝ) - 3 := by
              exact_mod_cast Zr hd i hne
            simpa [p0] using hg
          · have hne : i.1 ≠ 0 := fun h => hi (Fin.ext h)
            have hg : (pj d i : ℝ) ≤ (pj d ⟨0, by omega⟩ : ℝ) - 3 := by exact_mod_cast Zq hd i hne
            change (pj d i : ℝ) - (pj d ⟨0, by omega⟩ : ℝ) ≤ -3; linarith
        rw [jj2, abs_mul, abs_of_pos (exp_pos _)]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        nlinarith
    unfold pa; rw [← sqrt_sq (le_of_lt (exp_pos (-3 * pe d))), ← Real.sqrt_mul (sq_nonneg _)]
    apply sqrt_le_sqrt
    calc qc (ql d hd (false, b) u) (ql d hd (false, b) u)
        = ∑ i : Fin d, |ql d hd (false, b) u i| ^ 2 := sum_congr rfl fun i _ => by rw [sq_abs, sq]
      _ ≤ ∑ i : Fin d, (exp (-3 * pe d) * |u i|) ^ 2 :=
          sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (jcg i) 2
      _ = exp (-3 * pe d) ^ 2 * qc u u := by
          simp only [mul_pow, ← mul_sum, sq_abs]; congr 1; exact sum_congr rfl fun _ _ => sq _
  rcases x with ⟨a, b⟩
  cases a
  · exact jai b v
  · let U := px d
    have hU1 := q2 (d := d) (by omega); have hU2 := q3 (d := d) (by omega)
    have jiw : ql d hd (true, b) v = U.mulVec (ql d hd (false, b) (U.transpose.mulVec v)) := by
      have hg : (q9 d (true, b)).mulVec v =
          U.mulVec ((q9 d (false, b)).mulVec (U.transpose.mulVec v)) := by
        cases b <;> simp [q9, Za, P5, U, Matrix.mul_assoc, mulVec_mulVec]
      have hdot : qc (pc hd (true, b)) v = qc (pc hd (false, b)) (U.transpose.mulVec v) := by
        have hv : v = U.mulVec (U.transpose.mulVec v) := by
          rw [mulVec_mulVec, hU1, Matrix.one_mulVec]
        conv_lhs => rw [hv]
        exact zx hU2 _ _
      simp only [ql, Matrix.mulVec_sub, mulVec_smul, hg, hdot]
      rfl
    have jg1 : pa (U.transpose.mulVec v) = pa v := by apply Q6; rwa [Matrix.transpose_transpose]
    rw [jiw, Q6 hU2, ← jg1]; exact jai b (U.transpose.mulVec v)

private theorem Pc {d : ℕ} (hd : 3 ≤ d) (x : qf) (v : Q5 d) :
    pa (exp (-(pe d * (p0 d hd x : ℝ))) • (q9 d x).mulVec v) ≤ pa v := by
  have heq : exp (-(pe d * (p0 d hd x : ℝ))) • (q9 d x).mulVec v =
      (qc (pc hd x) v) • pc hd x + ql d hd x v := by
    simp [ql]
  have Kx : qc ((qc (pc hd x) v) • pc hd x) (ql d hd x v) = 0 := by rw [wd, Qj, mul_zero]
  have jn8 : qc (v - (qc (pc hd x) v) • pc hd x) (v - (qc (pc hd x) v) • pc hd x) =
      qc v v - (qc (pc hd x) v) ^ 2 := by
    rw [Z0, Pf, Pf, qx, wd, wd, qx, wg hd x, W7 v (pc hd x)]; ring
  have jhf : pa (ql d hd x v) ^ 2 ≤ qc v v - (qc (pc hd x) v) ^ 2 := by
    have jac : ∀ b : Bool, (q9 d (false, b)).mulVec (pc hd (false, b)) =
        exp (pe d * (p0 d hd (false, b) : ℝ)) • pc hd (false, b) := fun b => by
      ext i
      cases b
      · change (wi d).mulVec (pc hd (false, false)) i = exp (pe d * (p0 d hd (false, false) : ℝ)) *
            pc hd (false, false) i
        rw [wi, Matrix.mulVec_diagonal]; unfold pc; by_cases hi : i = w9 d hd false
        · subst hi; simp [p0, w9]
        · simp [Pi.single_eq_of_ne hi]
      · change (zq d).mulVec (pc hd (false, true)) i = exp (pe d * (p0 d hd (false, true) : ℝ)) *
            pc hd (false, true) i
        rw [zq, Matrix.mulVec_diagonal]; unfold pc; by_cases hi : i = w9 d hd true
        · subst hi; simp [p0, w9]
        · simp [Pi.single_eq_of_ne hi]
    have jgo : ql d hd x v = ql d hd x (v - (qc (pc hd x) v) • pc hd x) := by
      have h0 : ql d hd x (pc hd x) = 0 := by
        have hc : (q9 d x).mulVec (pc hd x) = exp (pe d * (p0 d hd x : ℝ)) • pc hd x := by
          rcases x with ⟨a, b⟩
          cases a
          · exact jac b
          · let U := px d
            have hU2 := q3 (d := d) (by omega)
            have hg : (q9 d (true, b)).mulVec (pc hd (true, b)) =
                U.mulVec ((q9 d (false, b)).mulVec (pc hd (false, b))) := by
              cases b
              · change (U * wi d * U.transpose).mulVec (U.mulVec (pc hd (false, false))) = _
                rw [mulVec_mulVec, Matrix.mul_assoc (U * wi d), hU2, Matrix.mul_one,
                  ← mulVec_mulVec]; rfl
              · change (U * zq d * U.transpose).mulVec (U.mulVec (pc hd (false, true))) = _
                rw [mulVec_mulVec, Matrix.mul_assoc (U * zq d), hU2, Matrix.mul_one,
                  ← mulVec_mulVec]; rfl
            rw [hg, jac b, mulVec_smul]; rfl
        simp [ql, hc, wg hd x, smul_smul, ← exp_add]
      rw [← Q7]
      have hsm : ql d hd x ((qc (pc hd x) v) • pc hd x) =
          (qc (pc hd x) v) • ql d hd x (pc hd x) := by
        ext i; simp only [ql, mulVec_smul, qx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hsm, h0, smul_zero, sub_zero]
    have k4 : exp (-3 * pe d) ≤ 1 := by
      have := wu hd; have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have h1 : 1 / (256 * (d : ℝ) ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
      exact this.trans h1
    have h1 : pa (ql d hd x v) ≤ pa (v - (qc (pc hd x) v) • pc hd x) := by
      rw [jgo]; exact (zn hd x _).trans (mul_le_of_le_one_left (qu _) k4)
    have h2 := pow_le_pow_left₀ (qu _) h1 2; rw [Pt, Pt, jn8] at h2; rwa [← Pt] at h2
  apply sqrt_le_sqrt; rw [heq, Qh Kx, wd, qx, wg hd x, mul_one, ← sq, ← Pt (ql d hd x v)]; linarith

private noncomputable def qg {d : ℕ} (hd : 3 ≤ d) (x y : qf) : ℝ :=
  if 0 ≤ qc (pc hd x) (pc hd y) then 1 else -1

private theorem wx (d : ℕ) (hd : 3 ≤ d) (x y : qf) :
    |qg hd x y| = 1 := by
  unfold qg; split_ifs <;> simp

private theorem Z8 (d : ℕ) (hd : 3 ≤ d) (x y : qf) :
    qg hd x y * qg hd x y = 1 := by
  unfold qg; split_ifs <;> norm_num

private theorem zy {d : ℕ} (hd : 3 ≤ d) {x y : qf} (hxy : x ≠ pk y) (v : z5 d hd y) :
    1 / (2 * (d : ℝ)) ≤ qg hd x y * qc (pc hd x) v.1 := by
  have kg : qg hd x y * qc (pc hd x) (pc hd y) = |qc (pc hd x) (pc hd y)| := by
    unfold qg; split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · push Not at h; rw [neg_one_mul, abs_of_neg h]
  have kf : |qg hd x y * (qc (pc hd x) v.1 - qc (pc hd x) (pc hd y))| ≤ 1 / (2 * (d : ℝ)) := by
    rw [abs_mul, wx, one_mul, ← Pf]; exact (W0 _ _).trans (by rw [zm hd x, one_mul]; exact v.2.2)
  have hge := Ws hd hxy
  have jmj : -(1 / (2 * (d : ℝ))) ≤ qg hd x y * (qc (pc hd x) v.1 - qc (pc hd x) (pc hd y)) :=
    (abs_le.mp kf).1
  have jx : qg hd x y * qc (pc hd x) v.1 = qg hd x y * qc (pc hd x) (pc hd y) + qg hd x y *
        (qc (pc hd x) v.1 - qc (pc hd x) (pc hd y)) := by ring
  have jlx : 1 / (d : ℝ) - 1 / (2 * (d : ℝ)) = 1 / (2 * (d : ℝ)) := by ring
  linarith

private noncomputable def p5 {d : ℕ} (hd : 3 ≤ d) (x y : qf) (v : Q5 d) : Q5 d :=
  (qg hd x y * exp (-(pe d * (p0 d hd x : ℝ)))) • (q9 d x).mulVec v

private theorem wq {d : ℕ} (hd : 3 ≤ d) (x y : qf) (v : Q5 d) :
    p5 hd x y v = (qg hd x y * qc (pc hd x) v) • pc hd x + qg hd x y • ql d hd x v := by
  simp [p5, ql, smul_sub, smul_smul, mul_comm (qg hd x y)]

private theorem qp {d : ℕ} (hd : 3 ≤ d) {x y : qf} (hxy : x ≠ pk y) (v : z5 d hd y) :
    1 / (2 * (d : ℝ)) ≤ pa (p5 hd x y v.1) ∧ pa (p5 hd x y v.1) ≤ 1 := by
  constructor
  · have hα := zy hd hxy v
    have j3 : 0 ≤ qg hd x y * qc (pc hd x) v.1 := le_trans (by positivity) hα
    have hle : qg hd x y * qc (pc hd x) v.1 ≤ pa (p5 hd x y v.1) := by
      rw [← sqrt_sq j3]; apply sqrt_le_sqrt
      rw [wq, Qh (by
        rw [wd, qx, Qj, mul_zero, mul_zero])]
      have h1 : qc ((qg hd x y * qc (pc hd x) v.1) • pc hd x)
          ((qg hd x y * qc (pc hd x) v.1) • pc hd x) =
          (qg hd x y * qc (pc hd x) v.1) ^ 2 := by
        rw [wd, qx, wg hd x, mul_one, sq]
      linarith [Qc (qg hd x y • ql d hd x v.1)]
    exact hα.trans hle
  · have hv1 : pa v.1 = 1 := by unfold pa; rw [v.2.1, sqrt_one]
    have h1 : p5 hd x y v.1 = qg hd x y •
        (exp (-(pe d * (p0 d hd x : ℝ))) • (q9 d x).mulVec v.1) := by
      rw [p5, smul_smul]
    rw [h1, qq, wx, one_mul]; exact (Pc hd x v.1).trans (le_of_eq hv1)

private noncomputable def pq {d : ℕ} {hd : 3 ≤ d} (x y : qf) (hxy : x ≠ pk y)
    (v : z5 d hd y) : z5 d hd x :=
  ⟨(pa (p5 hd x y v.1))⁻¹ • p5 hd x y v.1, by
    have hbd := qp hd hxy v
    have J9 : 0 < pa (p5 hd x y v.1) := lt_of_lt_of_le (by positivity) hbd.1
    refine ⟨?_, ?_⟩
    · rw [wd, qx, ← Pt]
      field_simp
    · let a := p5 hd x y v.1
      let α := qg hd x y * qc (pc hd x) v.1; let r := qg hd x y • ql d hd x v.1
      have ha : a = α • pc hd x + r := wq hd x y v.1
      have hα_pos : 0 ≤ α := le_trans (by positivity) (zy hd hxy v)
      have hv1 : pa v.1 = 1 := by unfold pa; rw [v.2.1, sqrt_one]
      have hr : pa r ≤ exp (-3 * pe d) := by
        rw [qq, wx, one_mul]; exact (zn hd x v.1).trans (by rw [hv1, mul_one])
      have jos : |pa a - α| ≤ pa r := by
        have hαn : α = pa (α • pc hd x) := by rw [qq, abs_of_nonneg hα_pos, zm hd x, mul_one]
        conv_lhs => rw [hαn]
        simpa [ha] using Pn a (α • pc hd x)
      have jq : (pa a)⁻¹ • a - pc hd x = (pa a)⁻¹ • ((α - pa a) • pc hd x + r) := by
        have hne_a : pa a ≠ 0 := ne_of_gt J9; ext i; have hai := congrFun ha i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hai ⊢
        rw [hai]; field_simp; ring
      have kv : (0 : ℝ) < (d : ℝ) := by positivity
      have kw : (pa a)⁻¹ ≤ 2 * (d : ℝ) := by
        have := inv_anti₀ (show (0 : ℝ) < 1 / (2 * (d : ℝ)) by positivity) hbd.1
        simpa [one_div] using this
      have kc := wu hd
      calc pa ((pa a)⁻¹ • a - pc hd x)
          = (pa a)⁻¹ * pa ((α - pa a) • pc hd x + r) := by rw [jq, qq, abs_of_pos (inv_pos.mpr J9)]
        _ ≤ (2 * (d : ℝ)) * (2 * exp (-3 * pe d)) := by
            apply mul_le_mul kw _ (qu _) (by positivity)
            calc pa ((α - pa a) • pc hd x + r)
                ≤ pa ((α - pa a) • pc hd x) + pa r := w6 _ _
              _ = |pa a - α| + pa r := by rw [qq, zm hd x, mul_one, abs_sub_comm]
              _ ≤ 2 * exp (-3 * pe d) := by linarith
        _ ≤ (2 * (d : ℝ)) * (2 * (1 / (256 * (d : ℝ) ^ 2))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 1 / (64 * (d : ℝ)) := by field_simp; ring
        _ ≤ 1 / (2 * (d : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)⟩

private theorem zz {d : ℕ} {hd : 3 ≤ d} {x y : qf} (hxy : x ≠ pk y) (v w : z5 d hd y) :
    po (pq x y hxy v) (pq x y hxy w) ≤ (1 / 4 : ℝ) * po v w := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have kv : (0 : ℝ) < (d : ℝ) := by positivity
  let cx := pc hd x; let ε := qg hd x y; let a := p5 hd x y v.1; let b := p5 hd x y w.1
  have hna := (qp hd hxy v).1; have hnb := (qp hd hxy w).1
  have Jz : 0 < pa a := lt_of_lt_of_le (by positivity) hna
  have Ju : 0 < pa b := lt_of_lt_of_le (by positivity) hnb
  have jcq : (pa a)⁻¹ ≤ 2 * (d : ℝ) := by
    simpa [one_div] using inv_anti₀ (show (0 : ℝ) < 1 / (2 * (d : ℝ)) by positivity) hna
  have jfm : (pa b)⁻¹ ≤ 2 * (d : ℝ) := by
    simpa [one_div] using inv_anti₀ (show (0 : ℝ) < 1 / (2 * (d : ℝ)) by positivity) hnb
  let rv := ε • ql d hd x v.1; let rw' := ε • ql d hd x w.1; let qv := (pa a)⁻¹ • rv
  let qw := (pa b)⁻¹ • rw'; let sv := (ε * qc cx v.1) / pa a; let sw := (ε * qc cx w.1) / pa b
  have kc := wu hd
  have hrw : pa rw' ≤ exp (-3 * pe d) := by
    have hw1 : pa w.1 = 1 := by unfold pa; rw [w.2.1, sqrt_one]
    rw [qq, wx, one_mul]; exact (zn hd x w.1).trans (by rw [hw1, mul_one])
  have hrv : pa rv ≤ exp (-3 * pe d) := by
    have hv1 : pa v.1 = 1 := by unfold pa; rw [v.2.1, sqrt_one]
    rw [qq, wx, one_mul]; exact (zn hd x v.1).trans (by rw [hv1, mul_one])
  have jl0 : pa (rv - rw') ≤ exp (-3 * pe d) * po v w := by
    have : rv - rw' = ε • ql d hd x (v.1 - w.1) := by rw [← smul_sub, Q7]
    rw [this, qq, wx, one_mul]; exact zn hd x (v.1 - w.1)
  have jfr : |pa b - pa a| ≤ po v w := by
    refine (Pn b a).trans ?_
    rw [P7]
    have jq : a - b = ε • (exp (-(pe d * (p0 d hd x : ℝ))) • (q9 d x).mulVec (v.1 - w.1)) := by
      simp [a, b, p5, ε, Matrix.mulVec_sub, smul_sub, smul_smul]
    rw [jq, qq, wx, one_mul]; exact Pc hd x (v.1 - w.1)
  have jot : pa (qv - qw) ≤ (2 * (d : ℝ) + 4 * (d : ℝ) ^ 2) * exp (-3 * pe d) * po v w := by
    have jx : qv - qw = (pa a)⁻¹ • (rv - rw') + ((pa a)⁻¹ - (pa b)⁻¹) • rw' := by
      simp [qv, qw, smul_sub, sub_smul]
    have jdu : |(pa a)⁻¹ - (pa b)⁻¹| ≤ 4 * (d : ℝ) ^ 2 * po v w := by
      have heq : (pa a)⁻¹ - (pa b)⁻¹ = (pa b - pa a) * ((pa a)⁻¹ * (pa b)⁻¹) := by field_simp
      rw [heq, abs_mul, abs_of_pos (mul_pos (inv_pos.mpr Jz) (inv_pos.mpr Ju))]
      calc |pa b - pa a| * ((pa a)⁻¹ * (pa b)⁻¹)
          ≤ po v w * ((2 * (d : ℝ)) * (2 * (d : ℝ))) := mul_le_mul jfr
              (mul_le_mul jcq jfm (inv_nonneg.mpr (le_of_lt Ju)) (by positivity))
              (mul_nonneg (inv_nonneg.mpr (le_of_lt Jz)) (inv_nonneg.mpr (le_of_lt Ju)))
              (p6 v w)
        _ = 4 * (d : ℝ) ^ 2 * po v w := by ring
    rw [jx]
    calc pa ((pa a)⁻¹ • (rv - rw') + ((pa a)⁻¹ - (pa b)⁻¹) • rw')
        ≤ (pa a)⁻¹ * pa (rv - rw') + |(pa a)⁻¹ - (pa b)⁻¹| * pa rw' := by
          have ht := w6 ((pa a)⁻¹ • (rv - rw')) (((pa a)⁻¹ - (pa b)⁻¹) • rw')
          rwa [qq, qq, abs_of_pos (inv_pos.mpr Jz)] at ht
      _ ≤ (2 * (d : ℝ)) * (exp (-3 * pe d) * po v w) +
          (4 * (d : ℝ) ^ 2 * po v w) * exp (-3 * pe d) :=
          add_le_add (mul_le_mul jcq jl0 (qu _) (by positivity)) (mul_le_mul jdu hrw (qu _)
              (mul_nonneg (by positivity) (p6 v w)))
      _ = (2 * (d : ℝ) + 4 * (d : ℝ) ^ 2) * exp (-3 * pe d) * po v w := by ring
  have jp2 : (1 / 2 : ℝ) ≤ sv := by
    have hα := zy hd hxy v
    have hle : pa a ≤ 2 * (ε * qc cx v.1) := by
      have h1 : pa a ≤ ε * qc cx v.1 + pa rv := by
        have jc9 : a = (ε * qc cx v.1) • cx + rv := wq hd x y v.1; rw [jc9]
        refine (w6 _ _).trans ?_
        rw [qq, zm hd x, mul_one, abs_of_nonneg (le_trans (by positivity) hα)]
      have jp3 : pa rv ≤ 1 / (2 * (d : ℝ)) := by
        calc pa rv ≤ 1 / (256 * (d : ℝ) ^ 2) := hrv.trans kc
          _ ≤ 1 / (2 * (d : ℝ)) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      linarith
    rw [show sv = (ε * qc cx v.1) / pa a from rfl, div_le_div_iff₀ (by norm_num) Jz]; linarith
  have jp6 : (1 / 2 : ℝ) ≤ sw := by
    have hβ := zy hd hxy w
    have hle : pa b ≤ 2 * (ε * qc cx w.1) := by
      have h1 : pa b ≤ ε * qc cx w.1 + pa rw' := by
        have jc9 : b = (ε * qc cx w.1) • cx + rw' := wq hd x y w.1; rw [jc9]
        refine (w6 _ _).trans ?_
        rw [qq, zm hd x, mul_one, abs_of_nonneg (le_trans (by positivity) hβ)]
      have jpa : pa rw' ≤ 1 / (2 * (d : ℝ)) := by
        calc pa rw' ≤ 1 / (256 * (d : ℝ) ^ 2) := hrw.trans kc
          _ ≤ 1 / (2 * (d : ℝ)) :=
              div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      linarith
    rw [show sw = (ε * qc cx w.1) / pa b from rfl, div_le_div_iff₀ (by norm_num) Ju]; linarith
  have joy : sv ^ 2 + pa qv ^ 2 = 1 := by
    have hu := (pq x y hxy v).2.1
    have jc9 : (pq x y hxy v).1 = sv • cx + qv := by
      change (pa a)⁻¹ • p5 hd x y v.1 = _; rw [wq hd x y v.1, smul_add, smul_smul]
      simp [sv, qv, rv, cx, ε, div_eq_inv_mul]
    have Kx : qc (sv • cx) qv = 0 := by simp [qv, rv, cx, wd, qx, Qj]
    rw [jc9, Qh Kx, wd, qx, wg hd x, mul_one, ← sq, ← Pt] at hu; exact hu
  have jpc : sw ^ 2 + pa qw ^ 2 = 1 := by
    have hu := (pq x y hxy w).2.1
    have jc9 : (pq x y hxy w).1 = sw • cx + qw := by
      change (pa b)⁻¹ • p5 hd x y w.1 = _; rw [wq hd x y w.1, smul_add, smul_smul]
      simp [sw, qw, rw', cx, ε, div_eq_inv_mul]
    have Kx : qc (sw • cx) qw = 0 := by simp [qw, rw', cx, wd, qx, Qj]
    rw [jc9, Qh Kx, wd, qx, wg hd x, mul_one, ← sq, ← Pt] at hu; exact hu
  have jop : |sv - sw| ≤ pa (qv - qw) := by
    have jox : pa qv ≤ 1 / 2 := by
      rw [qq, abs_of_pos (inv_pos.mpr Jz)]
      calc (pa a)⁻¹ * pa rv
          ≤ (2 * (d : ℝ)) * (1 / (256 * (d : ℝ) ^ 2)) :=
            mul_le_mul jcq (hrv.trans kc) (qu _) (by positivity)
        _ = 1 / (128 * (d : ℝ)) := by field_simp; ring
        _ ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have jpb : pa qw ≤ 1 / 2 := by
      rw [qq, abs_of_pos (inv_pos.mpr Ju)]
      calc (pa b)⁻¹ * pa rw'
          ≤ (2 * (d : ℝ)) * (1 / (256 * (d : ℝ) ^ 2)) :=
            mul_le_mul jfm (hrw.trans kc) (qu _) (by positivity)
        _ = 1 / (128 * (d : ℝ)) := by field_simp; ring
        _ ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have ki : (sv - sw) * (sv + sw) = (pa qw - pa qv) * (pa qw + pa qv) := by
      have : sv ^ 2 - sw ^ 2 = pa qw ^ 2 - pa qv ^ 2 := by linarith
      calc (sv - sw) * (sv + sw) = sv ^ 2 - sw ^ 2 := by ring
        _ = pa qw ^ 2 - pa qv ^ 2 := this
        _ = (pa qw - pa qv) * (pa qw + pa qv) := by ring
    have jas := congrArg abs ki; have jc8 : 0 < sv + sw := by linarith
    have ja5 : 0 ≤ pa qw + pa qv := add_nonneg (qu _) (qu _)
    rw [abs_mul, abs_mul, abs_of_pos jc8, abs_of_nonneg ja5, abs_sub_comm (pa qw)] at jas
    calc |sv - sw| = |sv - sw| * 1 := (mul_one _).symm
      _ ≤ |sv - sw| * (sv + sw) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |pa qv - pa qw| * (pa qw + pa qv) := jas
      _ ≤ pa (qv - qw) * 1 := mul_le_mul (Pn qv qw) (by linarith)
          ja5 (qu _)
      _ = pa (qv - qw) := mul_one _
  have jdq : (pq x y hxy v).1 - (pq x y hxy w).1 = (sv - sw) • cx + (qv - qw) := by
    change (pa a)⁻¹ • p5 hd x y v.1 - (pa b)⁻¹ • p5 hd x y w.1 = _
    rw [wq hd x y v.1, wq hd x y w.1]
    simp only [smul_add, smul_smul, sv, sw, qv, qw, rv, rw', cx, ε, div_eq_inv_mul, sub_smul]
    abel
  have jl9 : 2 * ((2 * (d : ℝ) + 4 * (d : ℝ) ^ 2) * exp (-3 * pe d)) ≤ 1 / 4 := by
    have h1 : 2 * (d : ℝ) + 4 * (d : ℝ) ^ 2 ≤ 5 * (d : ℝ) ^ 2 := by nlinarith
    calc 2 * ((2 * (d : ℝ) + 4 * (d : ℝ) ^ 2) * exp (-3 * pe d))
        ≤ 2 * ((5 * (d : ℝ) ^ 2) * (1 / (256 * (d : ℝ) ^ 2))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul h1 kc (le_of_lt (exp_pos _)) (by positivity)
      _ = 10 / 256 := by field_simp; ring
      _ ≤ 1 / 4 := by norm_num
  calc po (pq x y hxy v) (pq x y hxy w)
      = pa ((sv - sw) • cx + (qv - qw)) := by rw [po, jdq]
    _ ≤ |sv - sw| + pa (qv - qw) := by
        have ht := w6 ((sv - sw) • cx) (qv - qw); rwa [qq, zm hd x, mul_one] at ht
    _ ≤ 2 * pa (qv - qw) := by linarith
    _ ≤ 2 * ((2 * (d : ℝ) + 4 * (d : ℝ) ^ 2) * exp (-3 * pe d)) * po v w := by linarith
    _ ≤ (1 / 4 : ℝ) * po v w := mul_le_mul_of_nonneg_right jl9 (p6 v w)

private noncomputable def q4 {d : ℕ} (hd : 3 ≤ d) (x y : qf) (v : z5 d hd y) : ℝ :=
  log (pa ((q9 d x).mulVec v.1))

private theorem z7 {d : ℕ} (hd : 3 ≤ d) {x y : qf} (hxy : x ≠ pk y) (v : z5 d hd y) :
    q4 hd x y v = pe d * (p0 d hd x : ℝ) + log (pa (p5 hd x y v.1)) := by
  have jiw : pa (p5 hd x y v.1) = exp (-(pe d * (p0 d hd x : ℝ))) * pa ((q9 d x).mulVec v.1) := by
    rw [p5, qq, abs_mul, wx, one_mul, abs_of_pos (exp_pos _)]
  have j3 : 0 < pa (p5 hd x y v.1) := lt_of_lt_of_le (by positivity) (qp hd hxy v).1
  have hmv : pa ((q9 d x).mulVec v.1) = exp (pe d * (p0 d hd x : ℝ)) * pa (p5 hd x y v.1) := by
    rw [jiw, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  rw [q4, hmv, Real.log_mul (ne_of_gt (exp_pos _)) (ne_of_gt j3), log_exp]

private theorem Wc {d : ℕ} (hd : 3 ≤ d) {x y : qf} (hxy : x ≠ pk y) (v : z5 d hd y) :
    (q9 d x).mulVec v.1 = (qg hd x y * exp (q4 hd x y v)) • (pq x y hxy v).1 := by
  let sa := p5 hd x y v.1; have j3 : 0 < pa sa := lt_of_lt_of_le (by positivity) (qp hd hxy v).1
  rw [z7 hd hxy v, exp_add, exp_log j3]
  have hsa : sa = (qg hd x y * exp (-(pe d * (p0 d hd x : ℝ)))) • (q9 d x).mulVec v.1 := rfl
  change (q9 d x).mulVec v.1 = (qg hd x y * (exp (pe d * (p0 d hd x : ℝ)) * pa sa)) •
      ((pa sa)⁻¹ • sa)
  rw [smul_smul, mul_assoc (qg hd x y), mul_assoc (exp _),
    mul_inv_cancel₀ (ne_of_gt j3), mul_one, hsa, smul_smul]
  have h1 : qg hd x y * exp (pe d * (p0 d hd x : ℝ)) *
      (qg hd x y * exp (-(pe d * (p0 d hd x : ℝ)))) = 1 := by
    have hps := Z8 d hd x y
    have kc : exp (pe d * (p0 d hd x : ℝ)) * exp (-(pe d * (p0 d hd x : ℝ))) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    calc qg hd x y * exp (pe d * (p0 d hd x : ℝ)) * (qg hd x y * exp (-(pe d * (p0 d hd x : ℝ))))
        = (qg hd x y * qg hd x y) * (exp (pe d * (p0 d hd x : ℝ)) *
            exp (-(pe d * (p0 d hd x : ℝ)))) := by ring
      _ = 1 := by rw [hps, kc, one_mul]
  rw [h1, one_smul]

private theorem P3 {d : ℕ} (hd : 3 ≤ d) {x y : qf} (hxy : x ≠ pk y) (v : z5 d hd y) :
    pe d * (p0 d hd x : ℝ) - log (2 * (d : ℝ)) ≤ q4 hd x y v ∧
      q4 hd x y v ≤ pe d * (p0 d hd x : ℝ) := by
  obtain ⟨hlo, hhi⟩ := qp hd hxy v
  rw [z7 hd hxy v]
  have h1 : -log (2 * (d : ℝ)) ≤ log (pa (p5 hd x y v.1)) := by
    have hlt : log ((2 * (d : ℝ))⁻¹) ≤ log (pa (p5 hd x y v.1)) := by
      rw [← one_div]; exact log_le_log (by positivity) hlo
    rwa [Real.log_inv] at hlt
  have h2 : log (pa (p5 hd x y v.1)) ≤ 0 := Real.log_nonpos (le_trans (by positivity) hlo) hhi
  constructor <;> linarith

private theorem Zv {m p q : ℝ} (hm : 0 < m) (hp : m ≤ p) (hq : m ≤ q) :
    |log p - log q| ≤ |p - q| / m := by
  have je7 : ∀ {a b : ℝ}, m ≤ a → a ≤ b → log b - log a ≤ (b - a) / m := by
    intro a b ha hab; have j8 : 0 < a := lt_of_lt_of_le hm ha
    have jb6 : 0 < b := lt_of_lt_of_le j8 hab; rw [← log_div (ne_of_gt jb6) (ne_of_gt j8)]
    have h1 : log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos jb6 j8)
    have h2 : b / a - 1 = (b - a) / a := by field_simp
    rw [h2] at h1; exact h1.trans (div_le_div_of_nonneg_left (by linarith) hm ha)
  rcases le_total q p with hqp | hpq
  · rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log (lt_of_lt_of_le hm hq) hqp)),
      abs_of_nonneg (sub_nonneg.mpr hqp)]
    exact je7 hq hqp
  · rw [abs_sub_comm, abs_sub_comm p q,
      abs_of_nonneg (sub_nonneg.mpr (log_le_log (lt_of_lt_of_le hm hp) hpq)),
      abs_of_nonneg (sub_nonneg.mpr hpq)]
    exact je7 hp hpq

private theorem W2 {d : ℕ} (hd : 3 ≤ d) {x y : qf} (hxy : x ≠ pk y) (v w : z5 d hd y) :
    |q4 hd x y v - q4 hd x y w| ≤ 2 * (d : ℝ) * po v w := by
  rw [z7 hd hxy v, z7 hd hxy w, add_sub_add_left_eq_sub]
  have h1 := Zv (show (0 : ℝ) < 1 / (2 * (d : ℝ)) by positivity) (qp hd hxy v).1 (qp hd hxy w).1
  have h2 : |pa (p5 hd x y v.1) - pa (p5 hd x y w.1)| ≤ po v w := by
    refine (Pn _ _).trans ?_
    have jq : p5 hd x y v.1 - p5 hd x y w.1 = qg hd x y •
        (exp (-(pe d * (p0 d hd x : ℝ))) • (q9 d x).mulVec (v.1 - w.1)) := by
      simp [p5, Matrix.mulVec_sub, smul_sub, smul_smul]
    rw [jq, qq, wx, one_mul]; exact Pc hd x (v.1 - w.1)
  have h3 : |pa (p5 hd x y v.1) - pa (p5 hd x y w.1)| / (1 / (2 * (d : ℝ))) =
      2 * (d : ℝ) * |pa (p5 hd x y v.1) - pa (p5 hd x y w.1)| := by
    have : (d : ℝ) ≠ 0 := by positivity
    field_simp
  rw [h3] at h1; exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

private theorem Qk {d : ℕ} (hd : 3 ≤ d) (x y : qf) :
    Continuous (fun v : z5 d hd y => p5 hd x y v.1) := by
  have kr : Continuous fun v : z5 d hd y => (q9 d x).mulVec v.1 :=
    continuous_pi fun i => continuous_finsetSum Finset.univ fun j _ =>
      continuous_const.mul ((continuous_apply j).comp continuous_subtype_val)
  unfold p5
  exact (continuous_const : Continuous fun _ : z5 d hd y =>
    qg hd x y * exp (-(pe d * (p0 d hd x : ℝ)))).smul kr

private theorem pa3 {d : ℕ} (hd : 3 ≤ d) {x y : qf} (hxy : x ≠ pk y) :
    Continuous (pq (hd := hd) x y hxy) := by
  have hsc := Qk hd x y
  have hnm : Continuous (fun v : z5 d hd y => pa (p5 hd x y v.1)) :=
    Continuous.sqrt (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hsc).mul ((continuous_apply i).comp hsc))
  have kw : Continuous (fun v : z5 d hd y => (pa (p5 hd x y v.1))⁻¹) :=
    hnm.inv₀ fun v => ne_of_gt (lt_of_lt_of_le (by positivity)
      (qp hd hxy v).1)
  exact Continuous.subtype_mk (continuous_pi fun i => kw.mul ((continuous_apply i).comp hsc)) _

private theorem pa6 {d : ℕ} (hd : 3 ≤ d) {x y : qf} (hxy : x ≠ pk y) :
    Continuous (q4 hd x y) := by
  have hsc := Qk hd x y
  have hnm : Continuous (fun v : z5 d hd y => pa (p5 hd x y v.1)) :=
    Continuous.sqrt (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hsc).mul ((continuous_apply i).comp hsc))
  have heq : q4 hd x y = fun v => pe d * (p0 d hd x : ℝ) + log (pa (p5 hd x y v.1)) :=
    funext (z7 hd hxy)
  rw [heq]
  exact continuous_const.add (hnm.log fun v => ne_of_gt
    (lt_of_lt_of_le (by positivity) (qp hd hxy v).1))

private noncomputable def qs {d : ℕ} (hd : 3 ≤ d) :
    ∀ (w : List qf) (y : qf), zf y w → z5 d hd y → ℝ
  | [], _, _, _ => 0
  | x :: rest, y, h, v =>
    q4 hd x y v + qs hd rest x h.2 (pq x y h.1 v)

private theorem wa {d : ℕ} (hd : 3 ≤ d) :
    ∀ (w : List qf) (y : qf) (hw : zf y w) (v : z5 d hd y),
      pa ((w3 d w).mulVec v.1) = exp (qs hd w y hw v)
  | [], _, _, v => by
    simp only [w3, Matrix.one_mulVec, qs, exp_zero]; unfold pa; rw [v.2.1, sqrt_one]
  | x :: rest, y, hw, v => by
    rw [w3, ← mulVec_mulVec, Wc hd hw.1 v, mulVec_smul, qq, abs_mul, wx, one_mul,
      abs_of_pos (exp_pos _),
      wa (hd := hd) rest x hw.2 (pq x y hw.1 v),
      ← exp_add, qs]

private theorem W3 {d : ℕ} (hd : 3 ≤ d) :
    ∀ (w : List qf) (y : qf) (_hw : zf y w) (v : z5 d hd y) (z : Q5 d), pa ((w3 d w).mulVec z) ≤
        4 * (d : ℝ) * pa ((w3 d w).mulVec v.1) * pa z
  | [], _, _, v, z => by
    have hv1 : pa v.1 = 1 := by unfold pa; rw [v.2.1, sqrt_one]
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    simp only [w3, Matrix.one_mulVec, hv1, mul_one]
    exact le_mul_of_one_le_left (qu z) (by linarith)
  | x :: rest, y, hw, v, z => by
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have kv : (0 : ℝ) < (d : ℝ) := by positivity
    let M := w3 d rest; let cx := qm hd x; let Λ := exp (pe d * (p0 d hd x : ℝ))
    have hΛ_pos : 0 < Λ := exp_pos _
    have hih : ∀ u : Q5 d, pa (M.mulVec u) ≤ 4 * (d : ℝ) * pa (M.mulVec cx.1) * pa u :=
      W3 (hd := hd) rest x hw.2 cx
    have kh : 4 * (d : ℝ) * exp (-3 * pe d) ≤ 1 / (8 * (d : ℝ)) := by
      calc 4 * (d : ℝ) * exp (-3 * pe d)
          ≤ 4 * (d : ℝ) * (1 / (256 * (d : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left (wu hd) (by positivity)
        _ = 1 / (64 * (d : ℝ)) := by field_simp; ring
        _ ≤ 1 / (8 * (d : ℝ)) :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have jbw : 4 * (d : ℝ) * exp (-3 * pe d) ≤ 1 / 2 :=
      kh.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    have Kn : 0 ≤ pa (M.mulVec cx.1) := qu _
    have jp4 : pa (M.mulVec ((q9 d x).mulVec z)) ≤ (3 / 2 : ℝ) * Λ * pa (M.mulVec cx.1) * pa z := by
      rw [Zd hd x z, mulVec_smul, mulVec_add, mulVec_smul, qq, abs_of_pos hΛ_pos]
      have jgg : |qc cx.1 z| ≤ pa z := by simpa [cx, qm, zm hd x] using W0 (pc hd x) z
      have jcy : pa (M.mulVec (ql d hd x z)) ≤
          (4 * (d : ℝ) * exp (-3 * pe d)) * pa (M.mulVec cx.1) * pa z := by
        calc pa (M.mulVec (ql d hd x z))
            ≤ 4 * (d : ℝ) * pa (M.mulVec cx.1) * pa (ql d hd x z) := hih _
          _ ≤ 4 * (d : ℝ) * pa (M.mulVec cx.1) * (exp (-3 * pe d) * pa z) :=
              mul_le_mul_of_nonneg_left (zn hd x z) (by positivity)
          _ = (4 * (d : ℝ) * exp (-3 * pe d)) * pa (M.mulVec cx.1) * pa z := by ring
      have Kq : pa ((qc cx.1 z) • M.mulVec cx.1 + M.mulVec (ql d hd x z)) ≤
          (3 / 2 : ℝ) * pa (M.mulVec cx.1) * pa z := by
        calc pa ((qc cx.1 z) • M.mulVec cx.1 + M.mulVec (ql d hd x z))
            ≤ |qc cx.1 z| * pa (M.mulVec cx.1) + pa (M.mulVec (ql d hd x z)) := by
              have ht := w6 ((qc cx.1 z) • M.mulVec cx.1) (M.mulVec (ql d hd x z)); rwa [qq] at ht
          _ ≤ pa z * pa (M.mulVec cx.1) + (1 / 2 : ℝ) * pa (M.mulVec cx.1) * pa z :=
              add_le_add (mul_le_mul_of_nonneg_right jgg Kn) (jcy.trans (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right jbw Kn) (qu z)))
          _ = (3 / 2 : ℝ) * pa (M.mulVec cx.1) * pa z := by ring
      calc Λ * pa ((qc cx.1 z) • M.mulVec cx.1 + M.mulVec (ql d hd x z))
          ≤ Λ * ((3 / 2 : ℝ) * pa (M.mulVec cx.1) * pa z) :=
            mul_le_mul_of_nonneg_left Kq (le_of_lt hΛ_pos)
        _ = (3 / 2 : ℝ) * Λ * pa (M.mulVec cx.1) * pa z := by ring
    have jk1 : (3 / (8 * (d : ℝ))) * Λ * pa (M.mulVec cx.1) ≤
        pa (M.mulVec ((q9 d x).mulVec v.1)) := by
      rw [Zd hd x v.1, mulVec_smul, mulVec_add, mulVec_smul, qq, abs_of_pos hΛ_pos]
      have jhv : 1 / (2 * (d : ℝ)) ≤ |qc cx.1 v.1| := by
        have hp := zy hd hw.1 v
        have : |qg hd x y * qc (pc hd x) v.1| = |qc (pc hd x) v.1| := by rw [abs_mul, wx, one_mul]
        exact hp.trans ((le_abs_self _).trans (le_of_eq this))
      have hv1 : pa v.1 = 1 := by unfold pa; rw [v.2.1, sqrt_one]
      have jcy : pa (M.mulVec (ql d hd x v.1)) ≤ (1 / (8 * (d : ℝ))) * pa (M.mulVec cx.1) := by
        calc pa (M.mulVec (ql d hd x v.1))
            ≤ 4 * (d : ℝ) * pa (M.mulVec cx.1) * (exp (-3 * pe d) * 1) :=
              (hih _).trans (mul_le_mul_of_nonneg_left
                ((zn hd x v.1).trans (by rw [hv1])) (by positivity))
          _ = (4 * (d : ℝ) * exp (-3 * pe d)) * pa (M.mulVec cx.1) := by ring
          _ ≤ (1 / (8 * (d : ℝ))) * pa (M.mulVec cx.1) := mul_le_mul_of_nonneg_right kh Kn
      have jdj : |qc cx.1 v.1| * pa (M.mulVec cx.1) ≤
          pa ((qc cx.1 v.1) • M.mulVec cx.1 + M.mulVec (ql d hd x v.1)) +
            pa (M.mulVec (ql d hd x v.1)) := by
        have h1 := Z5 ((qc cx.1 v.1) • M.mulVec cx.1 + M.mulVec (ql d hd x v.1))
          (M.mulVec (ql d hd x v.1))
        simpa [add_sub_cancel_right, qq] using h1
      have hmain : (1 / (2 * (d : ℝ))) * pa (M.mulVec cx.1) ≤ |qc cx.1 v.1| * pa (M.mulVec cx.1) :=
        mul_le_mul_of_nonneg_right jhv Kn
      have jq : 1 / (2 * (d : ℝ)) - 1 / (8 * (d : ℝ)) = 3 / (8 * (d : ℝ)) := by field_simp; ring
      have kf : (3 / (8 * (d : ℝ))) * pa (M.mulVec cx.1) ≤
          pa ((qc cx.1 v.1) • M.mulVec cx.1 + M.mulVec (ql d hd x v.1)) := by
        have : (1 / (2 * (d : ℝ)) - 1 / (8 * (d : ℝ))) * pa (M.mulVec cx.1) ≤
            pa ((qc cx.1 v.1) • M.mulVec cx.1 + M.mulVec (ql d hd x v.1)) := by linarith
        rwa [jq] at this
      calc (3 / (8 * (d : ℝ))) * Λ * pa (M.mulVec cx.1)
          = Λ * ((3 / (8 * (d : ℝ))) * pa (M.mulVec cx.1)) := by ring
        _ ≤ Λ * pa ((qc cx.1 v.1) • M.mulVec cx.1 + M.mulVec (ql d hd x v.1)) :=
            mul_le_mul_of_nonneg_left kf (le_of_lt hΛ_pos)
    have h4d : (3 / 2 : ℝ) * Λ * pa (M.mulVec cx.1) =
        4 * (d : ℝ) * ((3 / (8 * (d : ℝ))) * Λ * pa (M.mulVec cx.1)) := by
      field_simp; ring
    rw [w3, ← mulVec_mulVec, ← mulVec_mulVec]
    calc pa (M.mulVec ((q9 d x).mulVec z))
        ≤ (4 * (d : ℝ) * ((3 / (8 * (d : ℝ))) * Λ * pa (M.mulVec cx.1))) * pa z := by rwa [← h4d]
      _ ≤ 4 * (d : ℝ) * pa (M.mulVec ((q9 d x).mulVec v.1)) * pa z := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left jk1 (by positivity)) (qu z)

private theorem w5 {d : ℕ} {hd : 3 ≤ d} (t : ℝ)
    {w : List qf} {y : qf} (hw : zf y w) (v : z5 d hd y) :
    exp (qs hd w y hw v + t * (pu w : ℝ)) ≤ frobNorm (w8 hd t w.reverse) ∧
    frobNorm (w8 hd t w.reverse) ≤ (4 * (d : ℝ) * sqrt (d : ℝ)) *
        exp (qs hd w y hw v + t * (pu w : ℝ)) := by
  rw [Wk, exp_add, mul_comm (exp (qs hd w y hw v))]
  have hv1 : pa v.1 = 1 := by unfold pa; rw [v.2.1, sqrt_one]
  have hlo : exp (qs hd w y hw v) ≤ ze (w3 d w) := by
    rw [← wa hd w y hw v]; simpa [hv1] using Wl (w3 d w) v.1
  have hhi : ze (w3 d w) ≤ (4 * (d : ℝ) * sqrt (d : ℝ)) * exp (qs hd w y hw v) := by
    have h1 := Qu (w3 d w) (mul_nonneg (by positivity) (qu _)) (W3 hd w y hw v)
    rw [wa hd w y hw v] at h1
    calc ze (w3 d w)
        ≤ sqrt (d : ℝ) * (4 * (d : ℝ) * exp (qs hd w y hw v)) := h1
      _ = (4 * (d : ℝ) * sqrt (d : ℝ)) * exp (qs hd w y hw v) := by ring
  constructor
  · exact mul_le_mul_of_nonneg_left hlo (le_of_lt (exp_pos _))
  · calc exp (t * (pu w : ℝ)) * ze (w3 d w)
        ≤ exp (t * (pu w : ℝ)) * ((4 * (d : ℝ) * sqrt (d : ℝ)) * exp (qs hd w y hw v)) :=
          mul_le_mul_of_nonneg_left hhi (le_of_lt (exp_pos _))
      _ = (4 * (d : ℝ) * sqrt (d : ℝ)) * (exp (t * (pu w : ℝ)) * exp (qs hd w y hw v)) := by ring

private theorem Qt {d : ℕ} (hd : 3 ≤ d) {t : ℝ} (j3 : ∀ (x y : qf), x ≠ pk y → ∀ v : z5 d hd y,
      0 < q4 hd x y v + t * (pg x : ℝ)) :
    ∀ {w : List qf} (_hne : w ≠ []) (y : qf) (hw : zf y w) (v : z5 d hd y),
      0 < qs hd w y hw v + t * (pu w : ℝ)
  | [], hne, _, _, _ => absurd rfl hne
  | [x], _, y, hw, v => by
    simpa [qs, pu] using j3 x y hw.1 v
  | x :: x' :: rest, _, y, hw, v => by
    have h1 := j3 x y hw.1 v; have h2 := Qt hd j3 (List.cons_ne_nil x' rest) x hw.2 (pq x y hw.1 v)
    simp only [qs, wn, Int.cast_add] at h2 ⊢; linarith

private theorem Q1 {d : ℕ} (hd : 3 ≤ d) {t : ℝ} (j3 : ∀ (x y : qf), x ≠ pk y → ∀ v : z5 d hd y,
      0 < q4 hd x y v + t * (pg x : ℝ)) :
    Injective (zw hd t) := by
  rw [injective_iff_map_eq_one]; intro f hf; by_contra hne
  have joi : f.toWord ≠ [] := mt FreeGroup.toWord_eq_nil_iff.mp hne; have jjg : Wj f.toWord := Zk f
  let w := f.toWord.reverse; have jm1 : w ≠ [] := by simp [w, joi]
  have K8 : Wj w := Ps jjg
  cases hwc : w with
  | nil => exact jm1 hwc
  | cons x rest =>
    rw [hwc] at K8; have jc5 : zf x (x :: rest) := ⟨qk x, K8⟩
    let v0 := qm hd x
    have jp : 0 < qs hd (x :: rest) x jc5 v0 + t * (pu (x :: rest) : ℝ) :=
      Qt hd j3 (List.cons_ne_nil x rest) x jc5 v0
    have je1 : (x :: rest).reverse = f.toWord := by rw [← hwc]; exact List.reverse_reverse f.toWord
    have jmm : pa ((w8 hd t f.toWord).val.mulVec v0.1) =
        exp (qs hd (x :: rest) x jc5 v0 + t * (pu (x :: rest) : ℝ)) := by
      rw [← je1, Wo, List.reverse_reverse, Qq, Matrix.smul_mulVec, qq, abs_of_pos (exp_pos _),
        wa hd (x :: rest) x jc5 v0, ← exp_add, add_comm]
    rw [zl] at hf; rw [hf, Units.val_one, Matrix.one_mulVec] at jmm
    have hv0 : pa v0.1 = 1 := by unfold pa; rw [v0.2.1, sqrt_one]
    rw [hv0] at jmm; linarith [Real.one_lt_exp_iff.mpr jp]

private theorem Ql {d : ℕ} (hd : 3 ≤ d) {t : ℝ} (j3 : ∀ (x y : qf), x ≠ pk y → ∀ v : z5 d hd y,
      0 < q4 hd x y v + t * (pg x : ℝ)) :
    Nonempty (ww hd t ≃* FreeGroup Bool) := by
  let φ : FreeGroup Bool →* ww hd t := (zw hd t).codRestrict (ww hd t) fun f => by
      rw [← Qz]; exact ⟨f, rfl⟩
  have hinj : Injective φ := fun a b hab => Q1 hd j3 (congrArg Subtype.val hab)
  have jfy : Surjective φ := fun ⟨g, hg⟩ => by
    rw [← Qz] at hg; obtain ⟨f, rfl⟩ := hg
    exact ⟨f, rfl⟩
  exact ⟨(MulEquiv.ofBijective φ ⟨hinj, jfy⟩).symm⟩

private theorem Pg {d : ℕ} (hd : 3 ≤ d) {t : ℝ} (j3 : ∀ (x y : qf), x ≠ pk y → ∀ v : z5 d hd y,
      0 < q4 hd x y v + t * (pg x : ℝ))
    {w₁ w₂ : List qf} (h₁ : Wj w₁) (h₂ : Wj w₂)
    (heq : w8 hd t w₁.reverse = w8 hd t w₂.reverse) :
    w₁ = w₂ := by
  have hr1 : FreeGroup.toWord (FreeGroup.mk w₁.reverse) = w₁.reverse := zv (Ps h₁)
  have hr2 : FreeGroup.toWord (FreeGroup.mk w₂.reverse) = w₂.reverse := zv (Ps h₂)
  have hl : zw hd t (FreeGroup.mk w₁.reverse) = zw hd t (FreeGroup.mk w₂.reverse) := by
    rw [zl, zl, hr1, hr2, heq]
  have hmk := Q1 hd j3 hl; have je1 : w₁.reverse = w₂.reverse := by rw [← hr1, ← hr2, hmk]
  exact List.reverse_injective je1

private def p9 : qf → ℕ → Type
  | _, 0 => PUnit
  | y, n + 1 => Σ x : {x : qf // x ≠ pk y}, p9 x.1 n

private instance Zg : ∀ (y : qf) (n : ℕ), Fintype (p9 y n)
  | _, 0 => inferInstanceAs (Fintype PUnit)
  | y, n + 1 =>
    letI : ∀ z : qf, Fintype (p9 z n) := fun z => Zg z n
    inferInstanceAs (Fintype (Σ x : {x : qf // x ≠ pk y}, p9 x.1 n))

private def ph : ∀ {y : qf} {n : ℕ}, p9 y n → List qf
  | _, 0, _ => []
  | _, _ + 1, ⟨x, rest⟩ => x.1 :: ph rest

private theorem Po : ∀ {y : qf} {n : ℕ} (w : p9 y n), (ph w).length = n
  | _, 0, _ => rfl
  | _, _ + 1, ⟨_, rest⟩ => by simp [ph, Po rest]

private theorem ps : ∀ {y : qf} {n : ℕ} (w : p9 y n), zf y (ph w)
  | _, 0, _ => trivial
  | _, _ + 1, ⟨x, rest⟩ => ⟨x.2, ps rest⟩

private theorem Pp : ∀ {y : qf} {n : ℕ}, Injective (@ph y n)
  | _, 0, ⟨⟩, ⟨⟩, _ => rfl
  | _, _ + 1, ⟨x₁, r₁⟩, ⟨x₂, r₂⟩, h => by
    simp only [ph, List.cons.injEq] at h; have hx : x₁ = x₂ := Subtype.ext h.1
    subst hx; exact congrArg (Sigma.mk x₁) (Pp h.2)

private def W8 : ∀ {y : qf} (w : List qf), zf y w → p9 y w.length
  | _, [], _ => PUnit.unit
  | _, x :: rest, h => ⟨⟨x, h.1⟩, W8 rest h.2⟩

private theorem Wm : ∀ {y : qf} (w : List qf) (hw : zf y w), ph (W8 w hw) = w
  | _, [], _ => rfl
  | _, x :: rest, h => congrArg (x :: ·) (Wm rest h.2)

private abbrev q7 (d : ℕ) (hd : 3 ≤ d) := ∀ y : qf, z5 d hd y → ℝ

private def pb : qf := (false, true)

private noncomputable def pr {d : ℕ} (hd : 3 ≤ d) : z5 d hd pb := qm hd pb

private noncomputable def pn {d : ℕ} (hd : 3 ≤ d) (s u : ℝ) (f : q7 d hd) : q7 d hd :=
  fun y v => ∑ x : {x : qf // x ≠ pk y}, exp (-s * q4 hd x.1 y v - u * (pg x.1 : ℝ)) *
      f x.1 (pq x.1 y x.2 v)

private theorem pa4 (d : ℕ) (hd : 3 ≤ d) (s u : ℝ) (f g : q7 d hd) :
    pn hd s u (fun y v => f y v + g y v) = fun y v => pn hd s u f y v + pn hd s u g y v := by
  funext y v; simp [pn, mul_add, sum_add_distrib]

private theorem Wp (d : ℕ) (hd : 3 ≤ d) (s u : ℝ) (f g : q7 d hd) :
    pn hd s u (fun y v => f y v - g y v) = fun y v => pn hd s u f y v - pn hd s u g y v := by
  funext y v; simp [pn, mul_sub, sum_sub_distrib]

private theorem zb (d : ℕ) (hd : 3 ≤ d) (s u c : ℝ) (f : q7 d hd) :
    pn hd s u (fun y v => c * f y v) = fun y v => c * pn hd s u f y v := by
  funext y v; simp only [pn, mul_sum]; exact sum_congr rfl fun _ _ => by ring

private theorem Qm (d : ℕ) (hd : 3 ≤ d) (s u : ℝ) {f g : q7 d hd} (h : ∀ y v, f y v ≤ g y v) :
    ∀ y v, pn hd s u f y v ≤ pn hd s u g y v :=
  fun _ _ => sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (h _ _) (le_of_lt (exp_pos _))

private theorem pa7 (d : ℕ) (hd : 3 ≤ d) (s u : ℝ) (n : ℕ) (f g : q7 d hd) :
    (pn hd s u)^[n] (fun y v => f y v + g y v) =
      fun y v => (pn hd s u)^[n] f y v + (pn hd s u)^[n] g y v := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, pa4, ih]

private theorem pa8 (d : ℕ) (hd : 3 ≤ d) (s u : ℝ) (n : ℕ) (f g : q7 d hd) :
    (pn hd s u)^[n] (fun y v => f y v - g y v) =
      fun y v => (pn hd s u)^[n] f y v - (pn hd s u)^[n] g y v := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, Wp, ih]

private theorem wr (d : ℕ) (hd : 3 ≤ d) (s u c : ℝ) (n : ℕ) (f : q7 d hd) :
    (pn hd s u)^[n] (fun y v => c * f y v) = fun y v => c * (pn hd s u)^[n] f y v := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, zb, ih]

private theorem we {d : ℕ} (hd : 3 ≤ d) (s u : ℝ) (n : ℕ) {f g : q7 d hd}
    (h : ∀ y v, f y v ≤ g y v) :
    ∀ y v, (pn hd s u)^[n] f y v ≤ (pn hd s u)^[n] g y v := by
  induction n generalizing f g with
  | zero => exact h
  | succ n ih =>
    intro y v; simp only [Function.iterate_succ_apply]; exact ih (Qm d hd s u h) y v

private theorem Qr (d : ℕ) (hd : 3 ≤ d) (s u : ℝ) :
    ∀ (n : ℕ) (y : qf) (v : z5 d hd y), (pn hd s u)^[n] (fun _ _ => 1) y v = ∑ w : p9 y n,
          exp (-s * qs hd (ph w) y (ps w) v - u * (pu (ph w) : ℝ))
  | 0, y, _ => by
    change (1 : ℝ) = ∑ w : PUnit, exp (-s * qs hd [] y trivial _ - u * (pu [] : ℝ)); simp [qs, pu]
  | n + 1, y, v => by
    rw [iterate_succ_apply']; unfold pn
    let F : (Σ x : {x : qf // x ≠ pk y}, p9 x.1 n) → ℝ := fun p => let pw : p9 y (n + 1) := p
      exp (-s * qs hd (ph pw) y (ps pw) v - u * (pu (ph pw) : ℝ))
    have jo : ∑ x : {x : qf // x ≠ pk y}, exp (-s * q4 hd x.1 y v - u * (pg x.1 : ℝ)) *
          (pn hd s u)^[n] (fun _ _ => 1) x.1 (pq x.1 y x.2 v) =
        ∑ x : {x : qf // x ≠ pk y}, ∑ rest : p9 x.1 n, F ⟨x, rest⟩ := by
      refine sum_congr rfl fun x _ => ?_
      rw [Qr d hd s u n x.1 (pq x.1 y x.2 v), mul_sum]; refine sum_congr rfl fun rest _ => ?_
      dsimp only [F]; rw [← exp_add]; congr 1
      change (-s * q4 hd x.1 y v - u * (pg x.1 : ℝ)) + (-s * qs hd (ph rest) x.1 (ps rest)
            (pq x.1 y x.2 v) - u * (pu (ph rest) : ℝ)) =
        -s * (q4 hd x.1 y v + qs hd (ph rest) x.1 (ps rest)
          (pq x.1 y x.2 v)) - u * (pu (x.1 :: ph rest) : ℝ)
      rw [wn, Int.cast_add]; ring
    exact jo.trans (Fintype.sum_sigma (f := F)).symm

private theorem W4 {Δ p q t : ℝ} (hΔ : 1 < Δ) (hp : 0 < p) (hpq : p ≤ q)
    (Jn : q / p ≤ Δ) (ht : 1 ≤ t) :
    log (((1 + q * t) * (1 + p)) / ((1 + p * t) * (1 + q))) ≤
      ((sqrt Δ - 1) / (sqrt Δ + 1)) * log t := by
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have hsΔ : 1 < sqrt Δ := by rw [← sqrt_one]; exact sqrt_lt_sqrt (by norm_num) hΔ
  let κ : ℝ := (sqrt Δ - 1) / (sqrt Δ + 1)
  have hκ_nn : 0 ≤ κ := div_nonneg (by linarith) (by linarith); let x : ℝ := log t
  have hx : 0 ≤ x := Real.log_nonneg ht; rcases eq_or_lt_of_le hx with hx0 | hx_pos
  · have ht1 : t = 1 := by
      have h0 := congrArg exp hx0.symm; dsimp only [x] at h0
      rwa [exp_log (lt_of_lt_of_le zero_lt_one ht), exp_zero] at h0
    subst ht1; have : ((1 + q * 1) * (1 + p)) / ((1 + p * 1) * (1 + q)) = 1 := by field_simp
    rw [this, log_one, mul_zero]
  let φ : ℝ → ℝ := fun z => log (1 + q * exp z) - log (1 + p * exp z)
  let φ' : ℝ → ℝ := fun z => (q - p) * exp z / ((1 + q * exp z) * (1 + p * exp z))
  have jb7 : ∀ z : ℝ, HasDerivAt φ (φ' z) z := fun z => by
    have h1 : HasDerivAt (fun z => 1 + q * exp z) (q * exp z) z := by
      simpa using ((Real.hasDerivAt_exp z).const_mul q).const_add 1
    have h2 : HasDerivAt (fun z => 1 + p * exp z) (p * exp z) z := by
      simpa using ((Real.hasDerivAt_exp z).const_mul p).const_add 1
    have Kp : 0 < 1 + q * exp z := by positivity
    have jjq : 0 < 1 + p * exp z := by positivity
    refine ((h1.log (ne_of_gt Kp)).sub (h2.log (ne_of_gt jjq))).congr_deriv ?_
    dsimp only [φ']; field_simp; ring
  have jfp : ContinuousOn φ (Set.Icc 0 x) := fun z _ => (jb7 z).continuousAt.continuousWithinAt
  obtain ⟨ξ, _, jk4⟩ := exists_hasDerivAt_eq_slope φ φ' hx_pos jfp (fun z _ => jb7 z)
  have J7 : (q - p) * exp ξ / ((1 + q * exp ξ) * (1 + p * exp ξ)) ≤ κ := by
    let sp := sqrt p; let sq' := sqrt q; have hsp : 0 < sp := Real.sqrt_pos.mpr hp
    have hsq' : 0 < sq' := Real.sqrt_pos.mpr hq; have jn1 : sp ^ 2 = p := sq_sqrt (le_of_lt hp)
    have jmg : sq' ^ 2 = q := sq_sqrt (le_of_lt hq)
    have jkw : (sp + sq') ^ 2 * exp ξ ≤ (1 + q * exp ξ) * (1 + p * exp ξ) := by
      have hid : (1 + q * exp ξ) * (1 + p * exp ξ) - (sp + sq') ^ 2 * exp ξ =
          (1 - sp * sq' * exp ξ) ^ 2 := by
        rw [← jn1, ← jmg]; ring
      linarith [sq_nonneg (1 - sp * sq' * exp ξ)]
    have jc7 : (q - p) * exp ξ / ((1 + q * exp ξ) * (1 + p * exp ξ)) ≤ (sq' - sp) / (sq' + sp) := by
      have jf0 : (q - p) * exp ξ / ((1 + q * exp ξ) * (1 + p * exp ξ)) ≤
          (q - p) * exp ξ / ((sp + sq') ^ 2 * exp ξ) :=
        div_le_div_of_nonneg_left (mul_nonneg (by linarith) (le_of_lt (exp_pos ξ)))
          (by positivity) jkw
      have heq : (q - p) * exp ξ / ((sp + sq') ^ 2 * exp ξ) = (sq' - sp) / (sq' + sp) := by
        have hqp : q - p = (sq' - sp) * (sq' + sp) := by rw [← jn1, ← jmg]; ring
        have ji8 : sq' + sp ≠ 0 := by positivity
        have jif : exp ξ ≠ 0 := ne_of_gt (exp_pos ξ); rw [hqp, add_comm sp sq']; field_simp
      rwa [heq] at jf0
    have hsr : sq' ≤ sqrt Δ * sp := by
      have h1 : q ≤ Δ * p := (div_le_iff₀ hp).mp Jn; have h2 := sqrt_le_sqrt h1
      rwa [Real.sqrt_mul (by linarith)] at h2
    have jl5 : (sq' - sp) / (sq' + sp) ≤ κ := by
      dsimp only [κ]; rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    exact jc7.trans jl5
  have jm6 : φ x - φ 0 ≤ κ * x := by
    have : φ x - φ 0 = φ' ξ * x := by
      have hs : φ' ξ = (φ x - φ 0) / x := by simpa [sub_zero] using jk4
      exact ((eq_div_iff (ne_of_gt hx_pos)).mp hs).symm
    rw [this]; exact mul_le_mul_of_nonneg_right J7 (le_of_lt hx_pos)
  have hφ_eq : φ x - φ 0 = log (((1 + q * t) * (1 + p)) / ((1 + p * t) * (1 + q))) := by
    dsimp only [φ, x]
    rw [exp_log (lt_of_lt_of_le zero_lt_one ht), exp_zero, mul_one, mul_one,
      log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring
  rwa [← hφ_eq]

private def zg {d : ℕ} {hd : 3 ≤ d} (M : ℝ) (f : q7 d hd) : Prop :=
  (∀ y v, 0 ≤ f y v) ∧ (∀ y v w, f y v ≤ exp (M * po v w) * f y w)

private def wk {d : ℕ} {hd : 3 ≤ d} (M : ℝ) (f : q7 d hd) : Prop :=
  (∀ y v, 0 < f y v) ∧ (∀ y v w, f y v ≤ exp (M * po v w) * f y w)

private def wp {d : ℕ} {hd : 3 ≤ d} (M : ℝ) (f g : q7 d hd) : Prop :=
  zg M (fun y v => g y v - f y v)

private theorem q6 {d : ℕ} {hd : 3 ≤ d} {M : ℝ} {f : q7 d hd} (hf : wk M f) : zg M f :=
  ⟨fun y v => le_of_lt (hf.1 y v), hf.2⟩

private theorem wz {d : ℕ} {hd : 3 ≤ d} {M1 M2 : ℝ} (hM : M1 ≤ M2)
    {f : q7 d hd} (hf : zg M1 f) : zg M2 f :=
  ⟨hf.1, fun y v w => (hf.2 y v w).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hM (p6 v w))) (hf.1 y w))⟩

private theorem Zm {d : ℕ} {hd : 3 ≤ d} {M : ℝ} {f g h : q7 d hd}
    (h1 : wp M f g) (h2 : wp M g h) : wp M f h := by
  refine ⟨fun y v => by linarith [h1.1 y v, h2.1 y v], fun y v w => ?_⟩
  have ha := h1.2 y v w; have hb := h2.2 y v w; linarith

private theorem Ph {d : ℕ} {hd : 3 ≤ d} {M c : ℝ} (hc : 0 ≤ c) {f g : q7 d hd}
    (h : wp M f g) : wp M (fun y v => c * f y v) (fun y v => c * g y v) := by
  refine ⟨fun y v => by nlinarith [h.1 y v], fun y v w => ?_⟩
  have := mul_le_mul_of_nonneg_left (h.2 y v w) hc; linarith

private theorem wy {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (u : ℝ)
    {f : q7 d hd} (hf : zg (4 * (d : ℝ) * s) f) :
    zg (3 * (d : ℝ) * s) (pn hd s u f) := by
  refine ⟨fun y v => sum_nonneg fun x _ =>
    mul_nonneg (le_of_lt (exp_pos _)) (hf.1 _ _), fun y v w => ?_⟩
  rw [pn, pn, mul_sum]; refine sum_le_sum fun x _ => ?_
  have Kg : -s * q4 hd x.1 y v - u * (pg x.1 : ℝ) ≤
      (-s * q4 hd x.1 y w - u * (pg x.1 : ℝ)) + 2 * (d : ℝ) * s * po v w := by
    have hl := (abs_le.mp (W2 hd x.2 v w)).1
    have : s * (q4 hd x.1 y w - q4 hd x.1 y v) ≤ s * (2 * (d : ℝ) * po v w) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hs)
    linarith
  have jk6 : f x.1 (pq x.1 y x.2 v) ≤ exp ((d : ℝ) * s * po v w) * f x.1 (pq x.1 y x.2 w) := by
    refine (hf.2 x.1 _ _).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hf.1 _ _))
    have hc := zz x.2 v w; have hds : 0 < (d : ℝ) * s := by positivity
    nlinarith
  calc exp (-s * q4 hd x.1 y v - u * (pg x.1 : ℝ)) * f x.1 (pq x.1 y x.2 v)
      ≤ exp ((-s * q4 hd x.1 y w - u * (pg x.1 : ℝ)) + 2 * (d : ℝ) * s * po v w) *
        (exp ((d : ℝ) * s * po v w) * f x.1 (pq x.1 y x.2 w)) :=
        mul_le_mul (Real.exp_le_exp.mpr Kg) jk6 (hf.1 _ _) (by positivity)
    _ = exp (3 * (d : ℝ) * s * po v w) * (exp (-s * q4 hd x.1 y w - u * (pg x.1 : ℝ)) *
          f x.1 (pq x.1 y x.2 w)) := by
        have h1 : exp ((-s * q4 hd x.1 y w - u * (pg x.1 : ℝ)) +
            2 * (d : ℝ) * s * po v w) * exp ((d : ℝ) * s * po v w) =
            exp (3 * (d : ℝ) * s * po v w) * exp (-s * q4 hd x.1 y w - u * (pg x.1 : ℝ)) := by
          rw [← exp_add, ← exp_add]; congr 1; ring
        rw [← mul_assoc, h1, mul_assoc]

private theorem pb3 {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (u : ℝ)
    {f g : q7 d hd} (h : wp (4 * (d : ℝ) * s) f g) :
    wp (4 * (d : ℝ) * s) (pn hd s u f) (pn hd s u g) := by
  have h1 := wz (show 3 * (d : ℝ) * s ≤ 4 * (d : ℝ) * s by
    have : 0 < (d : ℝ) * s := by positivity
    linarith) (wy hd hs u h)
  simpa [wp, Wp] using h1

private theorem W5 (y z : qf) :
    ∃ x : qf, x ≠ pk y ∧ z ≠ pk x := by
  by_cases h : y.1 = z.1
  · refine ⟨(!y.1, true), ?_, ?_⟩
    · intro heq; have h1 := congrArg Prod.fst heq; rcases y with ⟨b, _⟩
      cases b <;> simp [pk] at h1
    · intro heq; have h1 := congrArg Prod.fst heq; dsimp [pk] at h1
      rw [← h] at h1; rcases y with ⟨b, _⟩; cases b <;> simp at h1
  · refine ⟨y, qk y, ?_⟩
    intro heq; exact h (congrArg Prod.fst heq).symm

private noncomputable def zi {d : ℕ} (hd : 3 ≤ d) (s u : ℝ) : ℝ :=
  |s| * (pe d * (pj d ⟨0, by omega⟩ : ℝ) + log (2 * (d : ℝ))) + |u|

private theorem Q8 {d : ℕ} {hd : 3 ≤ d} {x y : qf} (hxy : x ≠ pk y) (v : z5 d hd y) :
    |q4 hd x y v| ≤ pe d * (pj d ⟨0, by omega⟩ : ℝ) + log (2 * (d : ℝ)) := by
  have j5 : 0 < pe d := by
    unfold pe
    have h1 : (1 : ℝ) < 4 * (d : ℝ) := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have : 0 < log (4 * (d : ℝ)) := log_pos h1
    positivity
  have jo0 : 0 < log (2 * (d : ℝ)) :=
    log_pos (by have : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith)
  have Ko : (0 : ℝ) ≤ (p0 d hd x : ℝ) ∧ (p0 d hd x : ℝ) ≤ (pj d ⟨0, by omega⟩ : ℝ) := by
    have hM : (1 : ℤ) ≤ (3 : ℤ) ^ (d - 2) := one_le_pow₀ (by norm_num)
    have hS : (0 : ℤ) ≤ ∑ k ∈ range (d - 3), (3 : ℤ) ^ k := sum_nonneg fun _ _ => by positivity
    have h0 := zh hd; have hl := zt hd; unfold p0; split_ifs
    · exact ⟨by exact_mod_cast (show (0 : ℤ) ≤ pj d ⟨0, by omega⟩ by linarith), le_rfl⟩
    · exact ⟨by exact_mod_cast (show (0 : ℤ) ≤ -pj d ⟨d - 1, by omega⟩ by linarith),
        by exact_mod_cast (show -pj d ⟨d - 1, by omega⟩ ≤ pj d ⟨0, by omega⟩ by linarith)⟩
  obtain ⟨hlo, hhi⟩ := P3 hd hxy v
  rw [abs_le]; constructor
  · nlinarith [Ko.1, Ko.2]
  · nlinarith [Ko.2]

private theorem zu {d : ℕ} (hd : 3 ≤ d) (s u : ℝ) {x y : qf} (hxy : x ≠ pk y) (v : z5 d hd y) :
    exp (-zi hd s u) ≤ exp (-s * q4 hd x y v - u * (pg x : ℝ)) ∧
    exp (-s * q4 hd x y v - u * (pg x : ℝ)) ≤ exp (zi hd s u) := by
  have jc3 : |(pg x : ℝ)| = 1 := by unfold pg; split_ifs <;> simp
  have jas : |-s * q4 hd x y v - u * (pg x : ℝ)| ≤ zi hd s u := by
    have h1 : |-s * q4 hd x y v - u * (pg x : ℝ)| ≤ |s| * |q4 hd x y v| + |u| * |(pg x : ℝ)| := by
      simpa [sub_eq_add_neg, abs_mul] using
        abs_add_le (-(s * q4 hd x y v)) (-(u * (pg x : ℝ)))
    rw [jc3, mul_one] at h1
    exact h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left (Q8 hxy v) (abs_nonneg s)) |u|)
  exact ⟨Real.exp_le_exp.mpr (abs_le.mp jas).1, Real.exp_le_exp.mpr (abs_le.mp jas).2⟩

private noncomputable def p4 {d : ℕ} (hd : 3 ≤ d) (s u : ℝ) : ℝ := 64 * exp (4 * zi hd s u + 8 * s)

private theorem qo {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (u : ℝ) :
    1 ≤ p4 hd s u := by
  have hwb : 0 ≤ zi hd s u := by
    unfold zi; have h1 := (abs_nonneg (q4 hd pb pb (pr hd))).trans (Q8 (qk pb) (pr hd))
    positivity
  have h1 : (1 : ℝ) ≤ exp (4 * zi hd s u + 8 * s) := one_le_exp (by linarith); unfold p4; linarith

private theorem Qd {d : ℕ} {hd : 3 ≤ d} {s u : ℝ} {f : q7 d hd}
    (hf : ∀ z w, 0 ≤ f z w) {x y : qf} (hxy : x ≠ pk y) (v : z5 d hd y) :
    exp (-s * q4 hd x y v - u * (pg x : ℝ)) * f x (pq x y hxy v) ≤ pn hd s u f y v := by
  let g : {z : qf // z ≠ pk y} → ℝ := fun z =>
    exp (-s * q4 hd z.1 y v - u * (pg z.1 : ℝ)) * f z.1 (pq z.1 y z.2 v)
  let z0 : {z : qf // z ≠ pk y} := ⟨x, hxy⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := g) (s := {z0}) (t := Finset.univ)
    (fun _ _ => mem_univ _) (fun z _ _ => mul_nonneg (le_of_lt (exp_pos _)) (hf z.1 _))
  rw [Finset.sum_singleton] at h; exact h

private theorem z8 {d : ℕ} {hd : 3 ≤ d} {s : ℝ} (hs : 0 < s) (u : ℝ)
    {f : q7 d hd} (hf : zg (4 * (d : ℝ) * s) f)
    (hne : ∃ y v, 0 < f y v) :
    let g := pn hd s u (pn hd s u f)
    wk (3 * (d : ℝ) * s) g ∧ ∀ y1 v₁ y2 v₂, g y1 v₁ ≤ p4 hd s u * g y2 v₂ := by
  intro g; have kv : (0 : ℝ) < (d : ℝ) := by positivity
  have jca : ∀ z v, exp (-4 * s) * f z (qm hd z) ≤ f z v ∧
      f z v ≤ exp (4 * s) * f z (qm hd z) := fun z v => by
    have h1 : 4 * (d : ℝ) * s * po v (qm hd z) ≤ 4 * s := by
      have := mul_le_mul_of_nonneg_left (za v (qm hd z)) (show 0 ≤ 4 * (d : ℝ) * s by positivity)
      have heq : 4 * (d : ℝ) * s * (1 / (d : ℝ)) = 4 * s := by field_simp
      rwa [heq] at this
    have h2 : 4 * (d : ℝ) * s * po (qm hd z) v ≤ 4 * s := by rw [z4]; exact h1
    refine ⟨?_, (hf.2 z v _).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (hf.1 _ _))⟩
    have h3 := (hf.2 z (qm hd z) v).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h2) (hf.1 _ _))
    calc exp (-4 * s) * f z (qm hd z)
        ≤ exp (-4 * s) * (exp (4 * s) * f z v) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = f z v := by
          rw [← mul_assoc, ← exp_add, show -4 * s + 4 * s = 0 by ring, exp_zero, one_mul]
  let S : ℝ := ∑ z : qf, f z (qm hd z)
  have jp1 : 0 < S := by
    obtain ⟨y0, v0, j3⟩ := hne
    have hcy : 0 < f y0 (qm hd y0) := by
      by_contra h0; push Not at h0
      have := (jca y0 v0).2; have hfz : f y0 (qm hd y0) = 0 := le_antisymm h0 (hf.1 _ _)
      rw [hfz, mul_zero] at this; linarith
    exact lt_of_lt_of_le hcy (single_le_sum (fun z _ => hf.1 z _) (mem_univ y0))
  obtain ⟨z0, hz0⟩ : ∃ z0 : qf, S / 4 ≤ f z0 (qm hd z0) := by
    by_contra Jl; push Not at Jl
    have hlt : S < ∑ _z : qf, S / 4 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun z _ => Jl z
    have Kc : Fintype.card qf = 4 := by change Fintype.card (Bool × Bool) = 4; simp
    simp only [sum_const, card_univ, Kc, nsmul_eq_mul] at hlt; linarith
  let B := zi hd s u
  have hlo : ∀ y v, (1 / 4 : ℝ) * exp (-2 * B - 4 * s) * S ≤ g y v := fun y v => by
    obtain ⟨x0, je8, jiq⟩ := W5 y z0
    let v1 := pq x0 y je8 v; let v2 := pq z0 x0 jiq v1
    have ht1 : exp (-B) * pn hd s u f x0 v1 ≤ g y v := by
      have jlq : ∀ a b, 0 ≤ pn hd s u f a b := fun a b =>
        sum_nonneg fun _ _ => mul_nonneg (le_of_lt (exp_pos _)) (hf.1 _ _)
      have Jv := Qd (s := s) (u := u) jlq je8 v
      exact (mul_le_mul_of_nonneg_right (zu hd s u je8 v).1 (jlq x0 v1)).trans
        Jv
    have ht2 : exp (-B) * (exp (-4 * s) * (S / 4)) ≤ pn hd s u f x0 v1 := by
      have Jv := Qd (s := s) (u := u) hf.1 jiq v1
      have hfv2 : exp (-4 * s) * (S / 4) ≤ f z0 v2 :=
        (mul_le_mul_of_nonneg_left hz0 (by positivity)).trans (jca z0 v2).1
      exact (mul_le_mul (zu hd s u jiq v1).1 hfv2 (by positivity) (by positivity)).trans Jv
    calc (1 / 4 : ℝ) * exp (-2 * B - 4 * s) * S
        = exp (-B) * (exp (-B) * (exp (-4 * s) * (S / 4))) := by
          rw [show -2 * B - 4 * s = -B + (-B + -4 * s) by ring, exp_add, exp_add]; ring
      _ ≤ exp (-B) * pn hd s u f x0 v1 := mul_le_mul_of_nonneg_left ht2 (by positivity)
      _ ≤ g y v := ht1
  have hhi : ∀ y v, g y v ≤ 16 * exp (2 * B + 4 * s) * S := fun y v => by
    have jc7 : ∀ x w, pn hd s u f x w ≤ exp (B + 4 * s) * S := fun x w => by
      calc pn hd s u f x w
          ≤ ∑ z : {z : qf // z ≠ pk x}, exp (B + 4 * s) * f z.1 (qm hd z.1) := by
            refine sum_le_sum fun z _ => ?_
            calc exp (-s * q4 hd z.1 x w - u * (pg z.1 : ℝ)) * f z.1 (pq z.1 x z.2 w)
                ≤ exp B * (exp (4 * s) * f z.1 (qm hd z.1)) :=
                  mul_le_mul (zu hd s u z.2 w).2 (jca z.1 _).2 (hf.1 _ _) (by positivity)
              _ = exp (B + 4 * s) * f z.1 (qm hd z.1) := by rw [exp_add, mul_assoc]
        _ ≤ ∑ z : qf, exp (B + 4 * s) * f z (qm hd z) := by
            let emb : {z : qf // z ≠ pk x} ↪ qf := Function.Embedding.subtype _
            let gf : qf → ℝ := fun z => exp (B + 4 * s) * f z (qm hd z)
            have hm := (Finset.sum_map (Finset.univ : Finset {z : qf // z ≠ pk x}) emb gf).symm
            refine hm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => mem_univ _)
              fun z _ _ => mul_nonneg (by positivity) (hf.1 z _))
        _ = exp (B + 4 * s) * S := (mul_sum _ _ _).symm
    have jmf : (Fintype.card {x : qf // x ≠ pk y} : ℝ) ≤ 16 := by
      have : Fintype.card {x : qf // x ≠ pk y} ≤ Fintype.card qf := Fintype.card_subtype_le _
      have hc : Fintype.card qf = 4 := by change Fintype.card (Bool × Bool) = 4; simp
      have : (Fintype.card {x : qf // x ≠ pk y} : ℝ) ≤ 4 := by exact_mod_cast (this.trans hc.le)
      linarith
    calc g y v
        ≤ ∑ _x : {x : qf // x ≠ pk y}, exp B * (exp (B + 4 * s) * S) :=
          sum_le_sum fun x _ => mul_le_mul (zu hd s u x.2 v).2
            (jc7 x _) (sum_nonneg fun _ _ => mul_nonneg (by positivity) (hf.1 _ _))
            (by positivity)
      _ = (Fintype.card {x : qf // x ≠ pk y} : ℝ) * (exp (2 * B + 4 * s) * S) := by
          rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc (exp B),
            ← exp_add, show B + (B + 4 * s) = 2 * B + 4 * s by ring]
      _ ≤ 16 * exp (2 * B + 4 * s) * S := by
          have : 0 ≤ exp (2 * B + 4 * s) * S := by positivity
          nlinarith
  have jjr : zg (4 * (d : ℝ) * s) (pn hd s u f) := wz (show 3 * (d : ℝ) * s ≤ 4 * (d : ℝ) * s by
          have hds : 0 < (d : ℝ) * s := by positivity
          linarith)
      (wy hd hs u hf)
  have jjc : zg (3 * (d : ℝ) * s) g := wy hd hs u jjr
  refine ⟨⟨fun y v => lt_of_lt_of_le (by positivity) (hlo y v), jjc.2⟩,
    fun y1 v₁ y2 v₂ => ?_⟩
  calc g y1 v₁
      ≤ 16 * exp (2 * B + 4 * s) * S := hhi y1 v₁
    _ = p4 hd s u * ((1 / 4 : ℝ) * exp (-2 * B - 4 * s) * S) := by
        unfold p4; change _ = 64 * exp (4 * B + 8 * s) * _
        have : exp (4 * B + 8 * s) * exp (-2 * B - 4 * s) =
            exp (2 * B + 4 * s) := by rw [← exp_add]; congr 1; ring
        calc 16 * exp (2 * B + 4 * s) * S
            = 16 * (exp (4 * B + 8 * s) * exp (-2 * B - 4 * s)) * S := by rw [this]
          _ = 64 * exp (4 * B + 8 * s) * ((1 / 4 : ℝ) * exp (-2 * B - 4 * s) * S) := by ring
    _ ≤ p4 hd s u * g y2 v₂ := mul_le_mul_of_nonneg_left (hlo y2 v₂) (by unfold p4; positivity)

private noncomputable def z9 {d : ℕ} (hd : 3 ≤ d) (s u : ℝ) : ℝ :=
  (8 * exp (4 * s) * p4 hd s u ^ 2) ^ 2

private theorem Pw {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (u : ℝ) :
    1 < z9 hd s u := by
  have hH := qo hd hs u; have he : 1 < exp (4 * s) := Real.one_lt_exp_iff.mpr (by linarith)
  have h1 : 1 ≤ p4 hd s u ^ 2 := by nlinarith
  have kg : 8 < 8 * exp (4 * s) * p4 hd s u ^ 2 := by nlinarith
  unfold z9; nlinarith

private theorem Pj {d : ℕ} {hd : 3 ≤ d} {s : ℝ} (hs : 0 < s) (u : ℝ)
    {g₁ g₂ : q7 d hd}
    (hg₁ : wk (3 * (d : ℝ) * s) g₁)
    (hH₁ : ∀ y1 v₁ y2 v₂, g₁ y1 v₁ ≤ p4 hd s u * g₁ y2 v₂)
    (hg₂ : wk (3 * (d : ℝ) * s) g₂)
    (hH₂ : ∀ y1 v₁ y2 v₂, g₂ y1 v₁ ≤ p4 hd s u * g₂ y2 v₂) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b / a ≤ z9 hd s u ∧ wp (4 * (d : ℝ) * s) (fun y v => a * g₁ y v) g₂ ∧
      wp (4 * (d : ℝ) * s) g₂ (fun y v => b * g₁ y v) := by
  let H := p4 hd s u; have hH1 : 1 ≤ H := qo hd hs u; have jj : 0 < H := by linarith
  let K := 8 * exp (4 * s) * H ^ 2; have jpg : 0 < K := by positivity
  have jo : ∀ (f1 f2 : q7 d hd),
      wk (3 * (d : ℝ) * s) f1 → (∀ y1 v₁ y2 v₂, f1 y1 v₁ ≤ H * f1 y2 v₂) →
      wk (3 * (d : ℝ) * s) f2 → (∀ y1 v₁ y2 v₂, f2 y1 v₁ ≤ H * f2 y2 v₂) →
      wp (4 * (d : ℝ) * s) (fun y v => (f2 pb (pr hd) / (f1 pb (pr hd) * K)) * f1 y v)
        f2 := by
    intro f1 f2 hf₁ hfH1 hf2 hfH2; let m₁ := f1 pb (pr hd)
    let m₂ := f2 pb (pr hd); have hm₁ : 0 < m₁ := hf₁.1 _ _; have hm₂ : 0 < m₂ := hf2.1 _ _
    let c := m₂ / (m₁ * K); have jp : 0 < c := by positivity
    have jfe : ∀ y v, f1 y v ≤ H * m₁ := fun y v => hfH1 y v pb (pr hd)
    have jf1 : ∀ y v, m₂ / H ≤ f2 y v := fun y v =>
      (div_le_iff₀ jj).mpr (by rw [mul_comm]; exact hfH2 pb (pr hd) y v)
    have he4 : 1 ≤ exp (4 * s) := one_le_exp (by linarith); refine ⟨fun y v => ?_, fun y v w => ?_⟩
    · have h1 : c * f1 y v ≤ m₂ / H := by
        calc c * f1 y v ≤ (m₂ / (m₁ * K)) * (H * m₁) :=
              mul_le_mul_of_nonneg_left (jfe y v) (le_of_lt jp)
          _ = (m₂ / H) / (8 * exp (4 * s)) := by dsimp [K]; field_simp
          _ ≤ m₂ / H := div_le_self (by positivity) (by linarith)
      linarith [jf1 y v]
    · let r := po v w
      have hr0 : 0 ≤ r := p6 v w
      have hdr : (d : ℝ) * r ≤ 1 := by
        have kv : (0 : ℝ) < (d : ℝ) := by positivity
        exact (le_div_iff₀' kv).mp (za v w)
      have hrhs : (d : ℝ) * s * r * (m₂ / H) ≤ exp (4 * (d : ℝ) * s * r) * f2 y w - f2 y v := by
        have kf : (exp (4 * (d : ℝ) * s * r) - exp (3 * (d : ℝ) * s * r)) *
            f2 y w ≤ exp (4 * (d : ℝ) * s * r) * f2 y w - f2 y v := by
          linarith [hf2.2 y v w]
        have jcw : (d : ℝ) * s * r ≤ exp (4 * (d : ℝ) * s * r) - exp (3 * (d : ℝ) * s * r) := by
          have h1 : (d : ℝ) * s * r ≤ exp ((d : ℝ) * s * r) - 1 := by
            linarith [add_one_le_exp ((d : ℝ) * s * r)]
          have h2 : (1 : ℝ) ≤ exp (3 * (d : ℝ) * s * r) := one_le_exp (by positivity)
          have ki : exp (4 * (d : ℝ) * s * r) - exp (3 * (d : ℝ) * s * r) =
              exp (3 * (d : ℝ) * s * r) * (exp ((d : ℝ) * s * r) - 1) := by
            rw [mul_sub, mul_one, ← exp_add]; congr 2; ring
          rw [ki]
          calc (d : ℝ) * s * r = 1 * ((d : ℝ) * s * r) := (one_mul _).symm
            _ ≤ exp (3 * (d : ℝ) * s * r) * (exp ((d : ℝ) * s * r) - 1) :=
              mul_le_mul h2 h1 (by positivity) (by positivity)
        exact (mul_le_mul jcw (jf1 y w) (by positivity)
          (le_trans (by positivity) jcw)).trans kf
      have jdk : c * (exp (4 * (d : ℝ) * s * r) * f1 y w - f1 y v) ≤
          (d : ℝ) * s * r * (m₂ / H) := by
        have joo : exp (-3 * (d : ℝ) * s * r) * f1 y w ≤ f1 y v := by
          have h := hf₁.2 y w v; rw [z4] at h
          calc exp (-3 * (d : ℝ) * s * r) * f1 y w
              ≤ exp (-3 * (d : ℝ) * s * r) * (exp (3 * (d : ℝ) * s * r) * f1 y v) :=
                mul_le_mul_of_nonneg_left h (by positivity)
            _ = f1 y v := by
                rw [← mul_assoc, ← exp_add, show -3 * (d : ℝ) * s * r + 3 * (d : ℝ) * s * r =
                  0 by ring, exp_zero, one_mul]
        have jgl : exp (4 * (d : ℝ) * s * r) - exp (-3 * (d : ℝ) * s * r) ≤
            exp (4 * s) * (7 * (d : ℝ) * s * r) := by
          have ki : exp (4 * (d : ℝ) * s * r) - exp (-3 * (d : ℝ) * s * r) =
              exp (4 * (d : ℝ) * s * r) * (1 - exp (-7 * (d : ℝ) * s * r)) := by
            rw [mul_sub, mul_one, ← exp_add]; congr 2; ring
          have h1 : 1 - exp (-7 * (d : ℝ) * s * r) ≤ 7 * (d : ℝ) * s * r := by
            linarith [add_one_le_exp (-7 * (d : ℝ) * s * r)]
          have h2 : exp (4 * (d : ℝ) * s * r) ≤ exp (4 * s) := Real.exp_le_exp.mpr (by
              calc 4 * (d : ℝ) * s * r = 4 * s * ((d : ℝ) * r) := by ring
                _ ≤ 4 * s * 1 := mul_le_mul_of_nonneg_left hdr (by positivity)
                _ = 4 * s := mul_one _)
          rw [ki]
          exact mul_le_mul h2 h1 (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
            have : 0 ≤ (d : ℝ) * s * r := by positivity
            linarith))) (by positivity)
        calc c * (exp (4 * (d : ℝ) * s * r) * f1 y w - f1 y v)
            ≤ c * ((exp (4 * (d : ℝ) * s * r) - exp (-3 * (d : ℝ) * s * r)) *
                f1 y w) := mul_le_mul_of_nonneg_left (by linarith) (le_of_lt jp)
          _ ≤ c * ((exp (4 * s) * (7 * (d : ℝ) * s * r)) * (H * m₁)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul jgl (jfe y w) (le_of_lt (hf₁.1 y w))
                (by positivity)) (le_of_lt jp)
          _ = (7 / 8 : ℝ) * ((d : ℝ) * s * r * (m₂ / H)) := by dsimp [c, K]; field_simp
          _ ≤ (d : ℝ) * s * r * (m₂ / H) := by
              have : 0 ≤ (d : ℝ) * s * r * (m₂ / H) := by positivity
              linarith
      have hcomb := jdk.trans hrhs
      change f2 y v - c * f1 y v ≤ exp (4 * (d : ℝ) * s * r) * (f2 y w - c * f1 y w); linarith
  let m₁ := g₁ pb (pr hd); let m₂ := g₂ pb (pr hd); have hm₁ : 0 < m₁ := hg₁.1 _ _
  have hm₂ : 0 < m₂ := hg₂.1 _ _; let a := m₂ / (m₁ * K); let b := (m₂ * K) / m₁
  have j8 : 0 < a := by positivity
  have h1 : wp (4 * (d : ℝ) * s) (fun y v => a * g₁ y v) g₂ := jo g₁ g₂ hg₁ hH₁ hg₂ hH₂
  have h2' := jo g₂ g₁ hg₂ hH₂ hg₁ hH₁
  have h2 : wp (4 * (d : ℝ) * s) g₂ (fun y v => b * g₁ y v) := by
    have hsm := Ph (le_of_lt (show 0 < b by positivity)) h2'
    have hba : (fun y v => b * ((m₁ / (m₂ * K)) * g₂ y v)) = g₂ := by
      funext y v; dsimp [b]; field_simp
    rwa [hba] at hsm
  have hab : a ≤ b := by
    have hpt := (Zm h1 h2).1 pb (pr hd); exact le_of_mul_le_mul_right (by linarith) hm₁
  have Jn : b / a ≤ z9 hd s u := by
    have : b / a = K ^ 2 := by dsimp [a, b]; field_simp
    rw [this]; exact le_rfl
  exact ⟨a, b, j8, hab, Jn, h1, h2⟩

private noncomputable def qn {d : ℕ} (hd : 3 ≤ d) (s u : ℝ) : ℝ :=
  (sqrt (z9 hd s u) - 1) / (sqrt (z9 hd s u) + 1)

private theorem w4 {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (u : ℝ) :
    0 < qn hd s u ∧ qn hd s u < 1 := by
  have hsΔ : 1 < sqrt (z9 hd s u) := by
    rw [← sqrt_one]; exact sqrt_lt_sqrt (by norm_num) (Pw hd hs u)
  unfold qn
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private theorem Q3 {d : ℕ} {hd : 3 ≤ d} {s : ℝ} (hs : 0 < s) (u : ℝ)
    {f g : q7 d hd} (_hf : wk (4 * (d : ℝ) * s) f) (hg : wk (4 * (d : ℝ) * s) g)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h1 : wp (4 * (d : ℝ) * s) (fun y v => α * g y v) f)
    (h2 : wp (4 * (d : ℝ) * s) f (fun y v => β * g y v)) :
    let T := fun h => pn hd s u (pn hd s u h)
    ∃ α' β' : ℝ, 0 < α' ∧ α' ≤ β' ∧ wp (4 * (d : ℝ) * s) (fun y v => α' * T g y v) (T f) ∧
      wp (4 * (d : ℝ) * s) (T f) (fun y v => β' * T g y v) ∧
      log (β' / α') ≤ qn hd s u * log (β / α) := by
  intro T; let M := 4 * (d : ℝ) * s
  have hαβ : α ≤ β := le_of_mul_le_mul_right (by linarith [(Zm h1 h2).1 pb (pr hd)]) (hg.1 _ _)
  have jat : 1 ≤ β / α := (one_le_div hα).mpr hαβ
  have hκ_nn : 0 ≤ qn hd s u := le_of_lt (w4 hd hs u).1
  let u1 : q7 d hd := fun y v => f y v - α * g y v
  let u2 : q7 d hd := fun y v => β * g y v - f y v
  by_cases hu1 : ∀ y v, u1 y v = 0
  · have jam : T f = fun y v => α * T g y v := by
      have : f = fun y v => α * g y v := funext fun y => funext fun v => sub_eq_zero.mp (hu1 y v)
      rw [this]; simp [T, zb]
    have jbd : wp M (T f) (T f) := ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩
    refine ⟨α, α, hα, le_rfl, ?_, ?_, ?_⟩
    · simpa [← jam] using jbd
    · simpa [← jam] using jbd
    · rw [div_self (ne_of_gt hα), log_one]
      exact mul_nonneg hκ_nn (Real.log_nonneg jat)
  by_cases hu2 : ∀ y v, u2 y v = 0
  · have jam : T f = fun y v => β * T g y v := by
      have : f = fun y v => β * g y v :=
        funext fun y => funext fun v => (sub_eq_zero.mp (hu2 y v)).symm
      rw [this]; simp [T, zb]
    have jbd : wp M (T f) (T f) := ⟨fun _ _ => by simp, fun _ _ _ => by simp⟩
    refine ⟨β, β, hβ, le_rfl, ?_, ?_, ?_⟩
    · simpa [← jam] using jbd
    · simpa [← jam] using jbd
    · rw [div_self (ne_of_gt hβ), log_one]
      exact mul_nonneg hκ_nn (Real.log_nonneg jat)
  push Not at hu1 hu2
  obtain ⟨y1, v₁, jo3⟩ := hu1
  obtain ⟨y2, v₂, jn3⟩ := hu2
  have ji8 : 0 < u1 y1 v₁ := lt_of_le_of_ne (h1.1 y1 v₁) (Ne.symm jo3)
  have jif : 0 < u2 y2 v₂ := lt_of_le_of_ne (h2.1 y2 v₂) (Ne.symm jn3)
  obtain ⟨hc1, hH1⟩ := z8 hs u h1 ⟨y1, v₁, ji8⟩
  obtain ⟨hc2, hH2⟩ := z8 hs u h2 ⟨y2, v₂, jif⟩
  obtain ⟨p, q, hp, hpq, hqp, jf0, jm0⟩ := Pj hs u hc2 hH2 hc1 hH1
  have hq : 0 < q := lt_of_lt_of_le hp hpq
  have jma : T u1 = fun y v => T f y v - α * T g y v := by simp [T, u1, Wp, zb]
  have jn6 : T u2 = fun y v => β * T g y v - T f y v := by simp [T, u2, Wp, zb]
  let α' := (α + p * β) / (1 + p); let β' := (α + q * β) / (1 + q)
  have hα' : 0 < α' := by positivity
  have hαβ' : α' ≤ β' := by
    dsimp [α', β']; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlo' : wp M (fun y v => α' * T g y v) (T f) := by
    have Jf : (fun y v => T f y v - α' * T g y v) =
        fun y v => (1 / (1 + p)) * (T u1 y v - p * T u2 y v) := by
      funext y v; rw [jma, jn6]; dsimp [α']; field_simp; ring
    change zg M (fun y v => T f y v - α' * T g y v); rw [Jf]
    exact ⟨fun y v => mul_nonneg (by positivity) (jf0.1 y v),
      fun y v w => by
        have := mul_le_mul_of_nonneg_left (jf0.2 y v w) (show 0 ≤ 1 / (1 + p) by positivity)
        linarith⟩
  have hhi' : wp M (T f) (fun y v => β' * T g y v) := by
    have Jf : (fun y v => β' * T g y v - T f y v) =
        fun y v => (1 / (1 + q)) * (q * T u2 y v - T u1 y v) := by
      funext y v; rw [jma, jn6]; dsimp [β']; field_simp; ring
    change zg M (fun y v => β' * T g y v - T f y v); rw [Jf]
    exact ⟨fun y v => mul_nonneg (by positivity) (jm0.1 y v),
      fun y v w => by
        have := mul_le_mul_of_nonneg_left (jm0.2 y v w) (show 0 ≤ 1 / (1 + q) by positivity)
        linarith⟩
  have Kj : log (β' / α') ≤ qn hd s u * log (β / α) := by
    have jau : β' / α' = ((1 + q * (β / α)) * (1 + p)) / ((1 + p * (β / α)) * (1 + q)) := by
      dsimp [α', β']; field_simp
    rw [jau]; exact W4 (Pw hd hs u) hp hpq hqp jat
  exact ⟨α', β', hα', hαβ', hlo', hhi', Kj⟩

private theorem zp {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (u : ℝ)
    {f g : q7 d hd} (hf : wk (4 * (d : ℝ) * s) f) (hg : wk (4 * (d : ℝ) * s) g) :
    ∀ m : ℕ, ∃ α β : ℝ, 0 < α ∧ α ≤ β ∧ wp (4 * (d : ℝ) * s)
        (fun y v => α * (pn hd s u)^[2 * (m + 1)] g y v)
        ((pn hd s u)^[2 * (m + 1)] f) ∧
      wp (4 * (d : ℝ) * s) ((pn hd s u)^[2 * (m + 1)] f)
        (fun y v => β * (pn hd s u)^[2 * (m + 1)] g y v) ∧
      log (β / α) ≤ qn hd s u ^ m * log (z9 hd s u)
  | 0 => by
    obtain ⟨hcf, hHf⟩ := z8 hs u (q6 hf) ⟨pb, pr hd, hf.1 _ _⟩
    obtain ⟨hcg, hHg⟩ := z8 hs u (q6 hg) ⟨pb, pr hd, hg.1 _ _⟩
    obtain ⟨a, b, ha, hab, Jn, h1, h2⟩ := Pj hs u hcg hHg hcf hHf
    refine ⟨a, b, ha, hab, ?_, ?_, ?_⟩
    · rw [iterate_succ_apply', iterate_succ_apply']; exact h1
    · rw [iterate_succ_apply', iterate_succ_apply']; exact h2
    · simp only [pow_zero, one_mul]
      exact log_le_log (div_pos (lt_of_lt_of_le ha hab) ha) Jn
  | m + 1 => by
    obtain ⟨α, β, hα, hαβ, h1, h2, Kj⟩ := zp hd hs u hf hg m
    have jae : ∀ (k : ℕ) {w : q7 d hd}, wk (4 * (d : ℝ) * s) w →
        wk (4 * (d : ℝ) * s) ((pn hd s u)^[k] w) := by
      intro k; induction k with
      | zero => intro _ hw; exact hw
      | succ k ih =>
        intro w hw; have hk := ih hw
        have jo := wz (show 3 * (d : ℝ) * s ≤ 4 * (d : ℝ) * s by
          have hds : 0 < (d : ℝ) * s := by positivity
          linarith)
          (wy hd hs u (q6 hk))
        rw [iterate_succ_apply']; refine ⟨fun y v => ?_, jo.2⟩
        have hne : Nonempty {x : qf // x ≠ pk y} := ⟨⟨y, qk y⟩⟩
        exact Finset.sum_pos (fun x _ => mul_pos (exp_pos _) (hk.1 _ _))
          Finset.univ_nonempty
    obtain ⟨α', β', hα', hαβ', h1', h2', hlog'⟩ := Q3 hs u (jae (2 * (m + 1)) hf)
        (jae (2 * (m + 1)) hg) hα (lt_of_lt_of_le hα hαβ) h1 h2
    have jbg : ∀ w : q7 d hd, pn hd s u (pn hd s u ((pn hd s u)^[2 * (m + 1)] w)) =
        (pn hd s u)^[2 * (m + 2)] w := fun w => by
      rw [show 2 * (m + 2) = (2 * (m + 1) + 1) + 1 by omega,
        iterate_succ_apply', iterate_succ_apply']
    have hκ_pos := (w4 hd hs u).1; refine ⟨α', β', hα', hαβ', ?_, ?_, ?_⟩
    · simpa only [jbg] using h1'
    · simpa only [jbg] using h2'
    · calc log (β' / α')
          ≤ qn hd s u * log (β / α) := hlog'
        _ ≤ qn hd s u * (qn hd s u ^ m * log (z9 hd s u)) :=
            mul_le_mul_of_nonneg_left Kj (le_of_lt hκ_pos)
        _ = qn hd s u ^ (m + 1) * log (z9 hd s u) := by rw [pow_succ']; ring

private theorem Pd {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s)
    {H δ : ℝ} (_hH : 1 ≤ H) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    {f g : q7 d hd}
    (hf1 : f pb (pr hd) = 1) (hg1 : g pb (pr hd) = 1)
    (jc4 : wk (4 * (d : ℝ) * s) g)
    (jeh : ∀ y v, g y v ≤ H)
    {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β)
    (h1 : wp (4 * (d : ℝ) * s) (fun y v => α * g y v) f)
    (h2 : wp (4 * (d : ℝ) * s) f (fun y v => β * g y v))
    (Kj : log (β / α) ≤ δ) :
    (∀ y v, |f y v - g y v| ≤ 2 * H * δ) ∧
    (∀ y v w, |(f y v - g y v) - (f y w - g y w)| ≤
      (16 * (d : ℝ) * s * exp (4 * s) * H * δ) * po v w) := by
  have hα_le : α ≤ 1 := by
    have := h1.1 pb (pr hd); dsimp only at this
    rw [hf1, hg1, mul_one] at this; linarith
  have hβ_ge : 1 ≤ β := by
    have := h2.1 pb (pr hd); dsimp only at this
    rw [hf1, hg1, mul_one] at this; linarith
  have k4 : exp δ ≤ 1 + 2 * δ := by
    have h3 : 1 ≤ (1 + 2 * δ) * exp (-δ) := by
      have h0 : 1 - δ / 32 ≤ exp (-δ / 32) := by linarith [add_one_le_exp (-δ / 32)]
      have h32 : (1 - δ / 32) ^ 32 ≤ exp (-δ) := (pow_le_pow_left₀ (by linarith) h0 32).trans (by
          rw [← exp_nat_mul]
          exact le_of_eq (congrArg exp (by rw [Nat.cast_ofNat]; ring)))
      have jo : ∀ a b : ℝ, a ≤ 1 + 2 * δ → 0 ≤ b → b ≤ 1 - δ / 32 →
          1 ≤ a * b ^ 32 → 1 ≤ (1 + 2 * δ) * exp (-δ) := fun a b ha hb0 hb hab =>
        hab.trans ((mul_le_mul ha (pow_le_pow_left₀ hb0 hb 32)
          (pow_nonneg hb0 32) (by linarith)).trans (mul_le_mul_of_nonneg_left h32 (by linarith)))
      by_cases c1 : δ ≤ 1 / 2
      · exact (show 1 ≤ (1 + 2 * δ) * (1 - δ) by nlinarith).trans
          (mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-δ)]) (by linarith))
      · by_cases c2 : δ ≤ 2 / 3
        · exact jo 2 (47 / 48) (by linarith) (by norm_num) (by linarith) (by norm_num)
        · by_cases c3 : δ ≤ 4 / 5
          · exact jo (7 / 3) (39 / 40) (by linarith) (by norm_num) (by linarith) (by norm_num)
          · by_cases c4 : δ ≤ 9 / 10
            · exact jo (13 / 5) (311 / 320) (by linarith) (by norm_num) (by linarith) (by norm_num)
            · exact jo (14 / 5) (31 / 32) (by linarith) (by norm_num) (by linarith) (by norm_num)
    have hm := mul_le_mul_of_nonneg_left h3 (le_of_lt (exp_pos δ))
    rwa [mul_one, mul_comm (1 + 2 * δ), ← mul_assoc, ← exp_add, add_neg_cancel,
      exp_zero, one_mul] at hm
  have hβα : β / α ≤ 1 + 2 * δ := by
    rw [← exp_log (div_pos (lt_of_lt_of_le hα hαβ) hα)]; exact (Real.exp_le_exp.mpr Kj).trans k4
  have hβ_ub : β - 1 ≤ 2 * δ := by
    have h1 : β ≤ β / α := (le_div_iff₀ hα).mpr (by nlinarith); linarith
  have hα_lb : 1 - α ≤ 2 * δ := by
    have h1 : 1 ≤ α * (1 + 2 * δ) := by have := (div_le_iff₀ hα).mp hβα; linarith
    linarith [mul_le_mul_of_nonneg_right hα_le (show 0 ≤ 2 * δ by linarith)]
  have ku : ∀ y v, |f y v - g y v| ≤ 2 * H * δ := fun y v => by
    have hgv := jeh y v; have jgr : 0 ≤ g y v := le_of_lt (jc4.1 y v); rw [abs_le]; refine ⟨?_, ?_⟩
    · have : -(2 * H * δ) ≤ -(1 - α) * g y v := by
        have := mul_le_mul hα_lb hgv jgr (by linarith); linarith
      linarith [h1.1 y v]
    · have : (β - 1) * g y v ≤ 2 * H * δ := by
        have := mul_le_mul hβ_ub hgv jgr (by linarith); linarith
      linarith [h2.1 y v]
  have Kf : ∀ {u : q7 d hd}, zg (4 * (d : ℝ) * s) u → ∀ {B : ℝ}, (∀ y v, u y v ≤ B) → ∀ y v w,
        |u y v - u y w| ≤ (4 * (d : ℝ) * s * exp (4 * s) * B) * po v w := by
    intro u hu B hB y v w; have hB0 : 0 ≤ B := le_trans (hu.1 y v) (hB y v)
    have Jr : ∀ a b : z5 d hd y,
        u y a - u y b ≤ (4 * (d : ℝ) * s * exp (4 * s) * B) * po a b := fun a b => by
      let r := po a b; have hr0 : 0 ≤ r := p6 a b
      have h4r : 4 * (d : ℝ) * s * r ≤ 4 * s := by
        have := mul_le_mul_of_nonneg_left (za a b) (show 0 ≤ 4 * (d : ℝ) * s by positivity)
        have heq : 4 * (d : ℝ) * s * (1 / (d : ℝ)) = 4 * s := by
          have : (d : ℝ) ≠ 0 := by positivity
          field_simp
        rwa [heq] at this
      have jbx : exp (4 * (d : ℝ) * s * r) - 1 ≤ 4 * (d : ℝ) * s * r * exp (4 * s) := by
        have h1 : 1 - 4 * (d : ℝ) * s * r ≤ exp (-(4 * (d : ℝ) * s * r)) := by
          linarith [add_one_le_exp (-(4 * (d : ℝ) * s * r))]
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (exp_pos (4 * (d : ℝ) * s * r)))
        rw [mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero] at h2
        have h3 : exp (4 * (d : ℝ) * s * r) * (4 * (d : ℝ) * s * r) ≤
            exp (4 * s) * (4 * (d : ℝ) * s * r) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h4r) (by positivity)
        linarith
      calc u y a - u y b
          ≤ (exp (4 * (d : ℝ) * s * r) - 1) * u y b := by linarith [hu.2 y a b]
        _ ≤ (4 * (d : ℝ) * s * r * exp (4 * s)) * B :=
            mul_le_mul jbx (hB y b) (hu.1 y b) (by positivity)
        _ = (4 * (d : ℝ) * s * exp (4 * s) * B) * r := by ring
    rw [abs_le]; exact ⟨by have := Jr w v; rw [z4] at this; linarith, Jr v w⟩
  refine ⟨ku, fun y v w => ?_⟩
  let u1 : q7 d hd := fun y v => f y v - α * g y v
  have jiv : ∀ y' v', u1 y' v' ≤ 2 * H * δ := fun y' v' => by
    have := h2.1 y' v'; have hgv := jeh y' v'; have jgr : 0 ≤ g y' v' := le_of_lt (jc4.1 y' v')
    have hβα_sub : β - α ≤ 2 * δ := by
      have h1 := (div_le_iff₀ hα).mp hβα
      linarith [mul_le_mul_of_nonneg_right hα_le (show 0 ≤ 2 * δ by linarith)]
    have hm := mul_le_mul hβα_sub hgv jgr (by linarith); dsimp [u1]; linarith
  have jx : (f y v - g y v) - (f y w - g y w) =
      (u1 y v - u1 y w) - (1 - α) * (g y v - g y w) := by dsimp [u1]; ring
  have hl1 := Kf h1 jiv y v w; have hl2 := Kf (q6 jc4) jeh y v w
  have h1α : 0 ≤ 1 - α := by linarith
  have h2' : |(1 - α) * (g y v - g y w)| ≤
      (2 * δ) * ((4 * (d : ℝ) * s * exp (4 * s) * H) * po v w) := by
    rw [abs_mul, abs_of_nonneg h1α]; exact mul_le_mul hα_lb hl2 (abs_nonneg _) (by linarith)
  have jdj : |(f y v - g y v) - (f y w - g y w)| ≤
      |u1 y v - u1 y w| + |(1 - α) * (g y v - g y w)| := by
    rw [jx]; exact abs_sub _ _
  have Kq : (4 * (d : ℝ) * s * exp (4 * s) * (2 * H * δ)) * po v w +
      (2 * δ) * ((4 * (d : ℝ) * s * exp (4 * s) * H) * po v w) =
      (16 * (d : ℝ) * s * exp (4 * s) * H * δ) * po v w := by ring
  linarith

private theorem qb {d : ℕ} {hd : 3 ≤ d} {s : ℝ} (hs : 0 < s) (u : ℝ)
    {f : q7 d hd} (hf : wk (4 * (d : ℝ) * s) f) :
    ∀ n : ℕ, wk (4 * (d : ℝ) * s) ((pn hd s u)^[n] f)
  | 0 => hf
  | n + 1 => by
    have hn := qb hs u hf n
    have jo := wz (show 3 * (d : ℝ) * s ≤ 4 * (d : ℝ) * s by
          have hds : 0 < (d : ℝ) * s := by positivity
          linarith)
      (wy hd hs u (q6 hn))
    rw [iterate_succ_apply']; refine ⟨fun y v => ?_, jo.2⟩
    have : Nonempty {x : qf // x ≠ pk y} := ⟨⟨y, qk y⟩⟩
    exact Finset.sum_pos (fun _ _ => mul_pos (exp_pos _) (hn.1 _ _)) Finset.univ_nonempty

private theorem ws {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) :
    wk (d := d) (hd := hd) (4 * (d : ℝ) * s) (fun _ _ => (1 : ℝ)) :=
  ⟨fun _ _ => zero_lt_one, fun _ v w => by
    rw [mul_one]; exact one_le_exp (mul_nonneg (by positivity) (p6 v w))⟩

private noncomputable def pb1 (d : ℕ) (hd : 3 ≤ d) (s u : ℝ) (n : ℕ) : q7 d hd :=
  fun y v => ((pn hd s u)^[n] (fun _ _ => 1) pb (pr hd))⁻¹ * (pn hd s u)^[n] (fun _ _ => 1) y v

private theorem z1 {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (u : ℝ) :
    ∃ (lam : ℝ) (h : q7 d hd), 0 < lam ∧ wk (3 * (d : ℝ) * s) h ∧ h pb (pr hd) = 1 ∧
      (∀ y1 v₁ y2 v₂, h y1 v₁ ≤ p4 hd s u * h y2 v₂) ∧
      pn hd s u h = (fun y v => lam * h y v) := by
  let L := pn hd s u; let H := p4 hd s u; have hH1 : 1 ≤ H := qo hd hs u; let κ := qn hd s u
  obtain ⟨hκ0, hκ1⟩ := w4 hd hs u
  let D0 := log (z9 hd s u); have hD0 : 0 < D0 := log_pos (Pw hd hs u)
  let seq : ℕ → q7 d hd := fun m => pb1 d hd s u (2 * (m + 1))
  have ko : ∀ m, seq m pb (pr hd) = 1 := fun m =>
    inv_mul_cancel₀ (ne_of_gt ((qb hs u (ws hd hs) (2 * (m + 1))).1 _ _))
  have jw : ∀ m, wk (3 * (d : ℝ) * s) (seq m) ∧
      (∀ y1 v₁ y2 v₂, seq m y1 v₁ ≤ H * seq m y2 v₂) := fun m => by
    have Ks := qb hs u (ws hd hs) (2 * m); obtain ⟨hc, hH⟩ := z8 hs u (q6 Ks) ⟨pb, pr hd, Ks.1 _ _⟩
    have heq : pn hd s u (pn hd s u (L^[2 * m] (fun _ _ => 1))) =
        L^[2 * (m + 1)] (fun _ _ => 1) := by
      change L (L (L^[2 * m] (fun _ _ => 1))) = _
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega,
        iterate_succ_apply', iterate_succ_apply']
    rw [heq] at hc hH; let c := (L^[2 * (m + 1)] (fun _ _ => 1) pb (pr hd))⁻¹
    have jp : 0 < c := inv_pos.mpr (hc.1 _ _)
    refine ⟨⟨fun y v => mul_pos jp (hc.1 y v), fun y v w => ?_⟩, fun y1 v₁ y2 v₂ => ?_⟩
    · have := mul_le_mul_of_nonneg_left (hc.2 y v w) (le_of_lt jp)
      change c * _ ≤ exp _ * (c * _); linarith
    · have := mul_le_mul_of_nonneg_left (hH y1 v₁ y2 v₂) (le_of_lt jp)
      change c * _ ≤ H * (c * _); linarith
  have jaf : ∀ m k : ℕ, κ ^ m * D0 ≤ 1 →
      ∀ y v, |seq (m + k) y v - seq m y v| ≤ 2 * H * (κ ^ m * D0) := by
    intro m k kh y v; have hfk := qb hs u (ws hd hs) (2 * k)
    obtain ⟨α, β, hα, hαβ, h1, h2, Kj⟩ := zp hd hs u hfk (ws hd hs) m
    have jdb : L^[2 * (m + 1)] (L^[2 * k] (fun _ _ => 1)) = L^[2 * (m + k + 1)] (fun _ _ => 1) := by
      rw [← iterate_add_apply, show 2 * (m + 1) + 2 * k = 2 * (m + k + 1) by omega]
    rw [jdb] at h1 h2; let c1 := (L^[2 * (m + k + 1)] (fun _ _ => 1) pb (pr hd))⁻¹
    let c2 := (L^[2 * (m + 1)] (fun _ _ => 1) pb (pr hd))⁻¹
    have hc1 : 0 < c1 := inv_pos.mpr ((qb hs u (ws hd hs) _).1 _ _)
    have hc2 : 0 < c2 := inv_pos.mpr ((qb hs u (ws hd hs) _).1 _ _); let α' := α * c1 / c2
    let β' := β * c1 / c2
    have h1' : wp (4 * (d : ℝ) * s) (fun y v => α' * seq m y v) (seq (m + k)) := by
      have hsm := Ph (le_of_lt hc1) h1
      have jau : (fun y v => c1 * (α * (pn hd s u)^[2 * (m + 1)] (fun _ _ => 1) y v)) =
          fun y v => α' * seq m y v := by
        have jk7 : c2 ≠ 0 := ne_of_gt hc2
        funext y' v'; change c1 * (α * L^[2 * (m + 1)] (fun _ _ => 1) y' v') =
          (α * c1 / c2) * (c2 * L^[2 * (m + 1)] (fun _ _ => 1) y' v')
        field_simp
      rw [jau] at hsm; exact hsm
    have h2' : wp (4 * (d : ℝ) * s) (seq (m + k)) (fun y v => β' * seq m y v) := by
      have hsm := Ph (le_of_lt hc1) h2
      have jau : (fun y v => c1 * (β * (pn hd s u)^[2 * (m + 1)] (fun _ _ => 1) y v)) =
          fun y v => β' * seq m y v := by
        have jk7 : c2 ≠ 0 := ne_of_gt hc2
        funext y' v'; change c1 * (β * L^[2 * (m + 1)] (fun _ _ => 1) y' v') =
          (β * c1 / c2) * (c2 * L^[2 * (m + 1)] (fun _ _ => 1) y' v')
        field_simp
      rw [jau] at hsm; exact hsm
    have Jn : β' / α' = β / α := by dsimp [α', β']; field_simp
    have K4 : wk (4 * (d : ℝ) * s) (seq m) := by
      obtain ⟨hc, _⟩ := jw m
      exact ⟨hc.1, (wz (show 3 * (d : ℝ) * s ≤ 4 * (d : ℝ) * s by
          have hds : 0 < (d : ℝ) * s := by positivity
          linarith)
        (q6 hc)).2⟩
    have jcj : ∀ y' v', seq m y' v' ≤ H := fun y' v' => by
      simpa [ko m] using (jw m).2 y' v' pb (pr hd)
    exact (Pd hd hs hH1 (mul_nonneg (pow_nonneg (le_of_lt hκ0) m) (le_of_lt hD0)) kh (ko (m + k))
      (ko m) K4 jcj (by positivity)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hαβ (le_of_lt hc1)) (le_of_lt hc2))
      h1' h2' (by rwa [Jn])).1 y v
  have jad : Tendsto (fun m : ℕ => κ ^ m * D0) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hκ0) hκ1).mul_const D0
  have jd3 : ∀ y v, CauchySeq (fun m => seq m y v) := fun y v => by
    rw [Metric.cauchySeq_iff]; intro ε hε; have jj : 0 < H := by linarith
    have je4 := (Metric.tendsto_atTop.mp jad) (min 1 (ε / (8 * H))) (by positivity)
    obtain ⟨N, hN⟩ := je4
    refine ⟨N, fun a ha b hb => ?_⟩
    have hκN : 0 < κ ^ N * D0 := mul_pos (pow_pos hκ0 N) hD0
    have hN1 : κ ^ N * D0 < min 1 (ε / (8 * H)) := by
      have hh := hN N (le_refl N); rwa [Real.dist_eq, sub_zero, abs_of_pos hκN] at hh
    have hda : |seq a y v - seq N y v| ≤ 2 * H * (κ ^ N * D0) := by
      obtain ⟨ka, rfl⟩ := Nat.exists_eq_add_of_le ha
      exact jaf N ka (le_of_lt (lt_of_lt_of_le hN1 (min_le_left _ _))) y v
    have hdb : |seq b y v - seq N y v| ≤ 2 * H * (κ ^ N * D0) := by
      obtain ⟨kb, rfl⟩ := Nat.exists_eq_add_of_le hb
      exact jaf N kb (le_of_lt (lt_of_lt_of_le hN1 (min_le_left _ _))) y v
    have jdj : |seq a y v - seq b y v| ≤ |seq a y v - seq N y v| + |seq b y v - seq N y v| := by
      simpa [abs_sub_comm (seq N y v) (seq b y v)] using
        abs_add_le (seq a y v - seq N y v) (seq N y v - seq b y v)
    have Ki : κ ^ N * D0 < ε / (8 * H) := lt_of_lt_of_le hN1 (min_le_right _ _)
    have : 4 * H * (κ ^ N * D0) < ε / 2 := by
      have := mul_lt_mul_of_pos_left Ki (show 0 < 4 * H by positivity)
      have heq : 4 * H * (ε / (8 * H)) = ε / 2 := by field_simp; ring
      rwa [heq] at this
    rw [Real.dist_eq]; linarith
  let h : q7 d hd := fun y v => Classical.choose (cauchySeq_tendsto_of_complete (jd3 y v))
  have kq : ∀ y v, Tendsto (fun m => seq m y v) atTop (nhds (h y v)) :=
    fun y v => Classical.choose_spec (cauchySeq_tendsto_of_complete (jd3 y v))
  have kg : h pb (pr hd) = 1 :=
    tendsto_nhds_unique (kq _ _) (by simpa only [ko] using tendsto_const_nhds)
  have jem : ∀ y1 v₁ y2 v₂, h y1 v₁ ≤ H * h y2 v₂ := fun y1 v₁ y2 v₂ =>
    le_of_tendsto_of_tendsto (kq y1 v₁) ((kq y2 v₂).const_mul H)
      (Filter.Eventually.of_forall fun m => (jw m).2 y1 v₁ y2 v₂)
  have j3 : ∀ y v, 0 < h y v := fun y v => by
    have := jem pb (pr hd) y v; rw [kg] at this; have jj : 0 < H := by linarith
    exact lt_of_lt_of_le (div_pos zero_lt_one jj) ((div_le_iff₀ jj).mpr (by rwa [mul_comm]))
  have jjh : ∀ y v w, h y v ≤ exp (3 * (d : ℝ) * s * po v w) * h y w :=
    fun y v w => le_of_tendsto_of_tendsto (kq y v) ((kq y w).const_mul _)
      (Filter.Eventually.of_forall fun m => (jw m).1.2 y v w)
  have jd : wk (3 * (d : ℝ) * s) h := ⟨j3, jjh⟩
  have jkb : wk (4 * (d : ℝ) * s) h := ⟨j3, (wz (show 3 * (d : ℝ) * s ≤ 4 * (d : ℝ) * s by
          have hds : 0 < (d : ℝ) * s := by positivity
          linarith)
      (q6 jd)).2⟩
  have ji7 : ∀ y v, Tendsto (fun m => L (seq m) y v) atTop (nhds (L h y v)) :=
    fun y v => tendsto_finsetSum _ fun x _ => (kq x.1 _).const_mul _
  have jbz : ∀ y v, Tendsto (fun m => (L (seq m) pb (pr hd))⁻¹ * L (seq m) y v)
        atTop (nhds (h y v)) := by
    intro y v; have jj : 0 < H := by linarith
    rw [tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp jad) (min 1 (ε / (8 * H))) (by positivity)
    have Ke := Metric.tendsto_atTop.mp (kq y v) (ε / 2) (by positivity)
    obtain ⟨N2, hN2⟩ := Ke
    refine ⟨max N N2, fun m hm => ?_⟩
    have hmN : N ≤ m := le_trans (le_max_left _ _) hm
    have hm2 : N2 ≤ m := le_trans (le_max_right _ _) hm
    have hκm : 0 < κ ^ m * D0 := mul_pos (pow_pos hκ0 m) hD0
    have jbj : κ ^ m * D0 < min 1 (ε / (8 * H)) := by
      have hh := hN m hmN; rwa [Real.dist_eq, sub_zero, abs_of_pos hκm] at hh
    obtain ⟨α, β, hα, hαβ, h1, h2, Kj⟩ := zp hd hs u (qb hs u (ws hd hs) 1) (ws hd hs) m
    let g1 : q7 d hd := fun y' v' => (L (seq m) pb (pr hd))⁻¹ * L (seq m) y' v'
    have K5 : ∀ y' v', g1 y' v' = (L^[2 * (m + 1)] (L (fun _ _ => 1)) pb (pr hd))⁻¹ *
          L^[2 * (m + 1)] (L (fun _ _ => 1)) y' v' := fun y' v' => by
      have jf3 : L (L^[2 * (m + 1)] (fun _ _ => 1)) = L^[2 * (m + 1)] (L (fun _ _ => 1)) :=
        (iterate_succ_apply' L (2 * (m + 1)) _).symm.trans
          (Function.iterate_succ_apply L (2 * (m + 1)) _)
      have hsm : L (seq m) = fun a b => (L^[2 * (m + 1)] (fun _ _ => 1) pb (pr hd))⁻¹ *
            L^[2 * (m + 1)] (L (fun _ _ => 1)) a b := by
        change pn hd s u (fun a b => _ * _) = _
        rw [zb]; change (fun a b => _ * L (L^[2 * (m + 1)] (fun _ _ => 1)) a b) = _; rw [jf3]
      have hc0 : L^[2 * (m + 1)] (fun _ _ => 1) pb (pr hd) ≠ 0 :=
        ne_of_gt ((qb hs u (ws hd hs) _).1 _ _)
      have hcL : L^[2 * (m + 1)] (L (fun _ _ => 1)) pb (pr hd) ≠ 0 := ne_of_gt ((qb hs u
          (qb hs u (ws hd hs) 1) (2 * (m + 1))).1 _ _)
      dsimp [g1]; rw [hsm]; field_simp
    let c1 := (L^[2 * (m + 1)] (L (fun _ _ => 1)) pb (pr hd))⁻¹
    let c2 := (L^[2 * (m + 1)] (fun _ _ => 1) pb (pr hd))⁻¹
    have hc1 : 0 < c1 := inv_pos.mpr ((qb hs u (qb hs u (ws hd hs) 1) (2 * (m + 1))).1 _ _)
    have hc2 : 0 < c2 := inv_pos.mpr ((qb hs u (ws hd hs) _).1 _ _); let α' := α * c1 / c2
    let β' := β * c1 / c2
    have h1' : wp (4 * (d : ℝ) * s) (fun a b => α' * seq m a b) g1 := by
      have hsm := Ph (le_of_lt hc1) h1
      have hr1 : (fun a b => c1 * L^[2 * (m + 1)] (L^[1] (fun _ _ => 1)) a b) = g1 := by
        funext a b; rw [K5]; rfl
      have hr1' : (fun a b => c1 * (pn hd s u)^[2 * (m + 1)]
          ((pn hd s u)^[1] (fun _ _ => 1)) a b) = g1 := hr1
      have hr2 : (fun a b => c1 * (α * (pn hd s u)^[2 * (m + 1)] (fun _ _ => 1) a b)) =
          fun a b => α' * seq m a b := by
        have : c2 ≠ 0 := ne_of_gt hc2
        funext a b; change c1 * (α * L^[2 * (m + 1)] (fun _ _ => 1) a b) =
          (α * c1 / c2) * (c2 * L^[2 * (m + 1)] (fun _ _ => 1) a b); field_simp
      rw [hr1', hr2] at hsm; exact hsm
    have h2' : wp (4 * (d : ℝ) * s) g1 (fun a b => β' * seq m a b) := by
      have hsm := Ph (le_of_lt hc1) h2
      have hr1' : (fun a b => c1 * (pn hd s u)^[2 * (m + 1)]
          ((pn hd s u)^[1] (fun _ _ => 1)) a b) = g1 := by funext a b; rw [K5]; rfl
      have hr2 : (fun a b => c1 * (β * (pn hd s u)^[2 * (m + 1)] (fun _ _ => 1) a b)) =
          fun a b => β' * seq m a b := by
        have : c2 ≠ 0 := ne_of_gt hc2
        funext a b; change c1 * (β * L^[2 * (m + 1)] (fun _ _ => 1) a b) =
          (β * c1 / c2) * (c2 * L^[2 * (m + 1)] (fun _ _ => 1) a b); field_simp
      rw [hr1', hr2] at hsm; exact hsm
    have jet : g1 pb (pr hd) = 1 := by
      rw [K5]; exact inv_mul_cancel₀ (ne_of_gt ((qb hs u
          (qb hs u (ws hd hs) 1) (2 * (m + 1))).1 _ _))
    have K4 : wk (4 * (d : ℝ) * s) (seq m) := ⟨(jw m).1.1, (wz
        (show 3 * (d : ℝ) * s ≤ 4 * (d : ℝ) * s by
          have hds : 0 < (d : ℝ) * s := by positivity
          linarith)
        (q6 (jw m).1)).2⟩
    have jcj : ∀ a b, seq m a b ≤ H := fun a b => by simpa [ko m] using (jw m).2 a b pb (pr hd)
    have Jn : β' / α' = β / α := by dsimp [α', β']; field_simp
    have hd1 : |g1 y v - seq m y v| ≤ 2 * H * (κ ^ m * D0) := (Pd hd hs hH1 (le_of_lt hκm)
        (le_of_lt (lt_of_lt_of_le jbj (min_le_left _ _)))
        jet (ko m) K4 jcj (by positivity)
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hαβ (le_of_lt hc1)) (le_of_lt hc2))
        h1' h2' (by rwa [Jn])).1 y v
    have hd2 : |seq m y v - h y v| < ε / 2 := by simpa [Real.dist_eq] using hN2 m hm2
    have Ki : κ ^ m * D0 < ε / (8 * H) := lt_of_lt_of_le jbj (min_le_right _ _)
    have hbd1 : 2 * H * (κ ^ m * D0) < ε / 2 := by
      have := mul_lt_mul_of_pos_left Ki (show 0 < 2 * H by positivity)
      have heq : 2 * H * (ε / (8 * H)) = ε / 4 := by field_simp; ring
      rw [heq] at this; linarith
    have jdj : |g1 y v - h y v| ≤ |g1 y v - seq m y v| + |seq m y v - h y v| := by
      simpa using abs_add_le (g1 y v - seq m y v) (seq m y v - h y v)
    rw [Real.dist_eq]; change |g1 y v - h y v| < ε; linarith
  let lam := L h pb (pr hd); have Jb : 0 < lam := (qb hs u jkb 1).1 pb (pr hd)
  have je3 : L h = fun y v => lam * h y v := by
    funext y v
    have ht1 : Tendsto (fun m => (L (seq m) pb (pr hd))⁻¹ * L (seq m) y v)
        atTop (nhds (lam⁻¹ * L h y v)) :=
      ((ji7 pb (pr hd)).inv₀ (ne_of_gt Jb)).mul (ji7 y v)
    have heq := tendsto_nhds_unique ht1 (jbz y v); have := congrArg (lam * ·) heq
    simpa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt Jb)] using this
  exact ⟨lam, h, Jb, jd, kg, jem, je3⟩

private noncomputable def qe {d : ℕ} (hd : 3 ≤ d) (s u : ℝ) : ℝ :=
  if hs : 0 < s then Classical.choose (z1 hd hs u) else 0

private noncomputable def qz {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (u : ℝ) :
    q7 d hd :=
  Classical.choose (Classical.choose_spec (z1 hd hs u))

private theorem p7 {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (u : ℝ) :
    0 < qe hd s u ∧
    wk (3 * (d : ℝ) * s) (qz hd hs u) ∧
    qz hd hs u pb (pr hd) = 1 ∧
    (∀ y1 v₁ y2 v₂, qz hd hs u y1 v₁ ≤ p4 hd s u * qz hd hs u y2 v₂) ∧
    pn hd s u (qz hd hs u) = fun y v => qe hd s u * qz hd hs u y v := by
  have joh := Classical.choose_spec (Classical.choose_spec (z1 hd hs u))
  simpa only [qe, dif_pos hs, qz] using joh

private theorem Pk {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (u : ℝ) (n : ℕ) :
    (pn hd s u)^[n] (qz hd hs u) = fun y v => qe hd s u ^ n * qz hd hs u y v := by
  obtain ⟨_, _, _, _, je3⟩ := p7 hd hs u
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, zb, je3]; funext y v; rw [pow_succ]; ring

private theorem qy {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (u : ℝ) (y : qf) (v : z5 d hd y) :
    (p4 hd s u)⁻¹ ≤ qz hd hs u y v ∧ qz hd hs u y v ≤ p4 hd s u := by
  obtain ⟨_, _, kg, hH, _⟩ := p7 hd hs u
  have jj : 0 < p4 hd s u := lt_of_lt_of_le zero_lt_one (qo hd hs u)
  refine ⟨?_, by simpa [kg] using hH y v pb (pr hd)⟩
  have h1 := hH pb (pr hd) y v; rw [kg] at h1; rwa [inv_eq_one_div, div_le_iff₀ jj, mul_comm]

private theorem zo {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (u : ℝ)
    {f : q7 d hd} {m M μ : ℝ} (hm : 0 < m) (hμ : 0 < μ)
    (hlo : ∀ y v, m ≤ f y v) (hhi : ∀ y v, f y v ≤ M)
    (jq : ∀ y v, pn hd s u f y v ≤ μ * f y v) :
    qe hd s u ≤ μ := by
  have hM : 0 < M := lt_of_lt_of_le hm ((hlo _ _).trans (hhi pb (pr hd))); let h := qz hd hs u
  let H := p4 hd s u; have jj : 0 < H := lt_of_lt_of_le zero_lt_one (qo hd hs u)
  have K3 : ∀ n : ℕ, ∀ y v, (pn hd s u)^[n] f y v ≤ μ ^ n * f y v := by
    intro n; induction n with
    | zero => intro y v; simp
    | succ n ih =>
      intro y v; rw [iterate_succ_apply']
      calc pn hd s u ((pn hd s u)^[n] f) y v
          ≤ pn hd s u (fun a b => μ ^ n * f a b) y v := Qm d hd s u (ih) y v
        _ = μ ^ n * pn hd s u f y v := by rw [zb]
        _ ≤ μ ^ n * (μ * f y v) := mul_le_mul_of_nonneg_left (jq y v) (by positivity)
        _ = μ ^ (n + 1) * f y v := by rw [pow_succ]; ring
  have J1 : ∀ n : ℕ, (qe hd s u / μ) ^ n ≤ H * M / m := fun n => by
    have hhf : ∀ y v, h y v ≤ (H / m) * f y v := fun y v => by
      calc h y v ≤ H := (qy hd hs u y v).2
        _ = (H / m) * m := by field_simp
        _ ≤ (H / m) * f y v := mul_le_mul_of_nonneg_left (hlo y v) (by positivity)
    have h1 := we hd s u n hhf pb (pr hd); rw [Pk hd hs u n, wr] at h1
    dsimp only at h1; rw [(p7 hd hs u).2.2.1, mul_one] at h1
    have h2 : qe hd s u ^ n ≤ (H * M / m) * μ ^ n := by
      calc qe hd s u ^ n
          ≤ (H / m) * (μ ^ n * f pb (pr hd)) :=
            h1.trans (mul_le_mul_of_nonneg_left (K3 n _ _) (by positivity))
        _ ≤ (H / m) * (μ ^ n * M) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hhi _ _) (by positivity))
              (by positivity)
        _ = (H * M / m) * μ ^ n := by ring
    rw [div_pow]; exact (div_le_iff₀ (by positivity)).mpr h2
  by_contra hgt; push Not at hgt
  have h1 : 1 < qe hd s u / μ := (one_lt_div hμ).mpr hgt
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt h1).eventually_gt_atTop (H * M / m))
  linarith [J1 n, hn n (le_refl n)]

private theorem Pa {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (u : ℝ)
    {f : q7 d hd} {m M μ : ℝ} (hm : 0 < m) (hμ : 0 < μ)
    (hlo : ∀ y v, m ≤ f y v) (hhi : ∀ y v, f y v ≤ M)
    (ku : ∀ y v, μ * f y v ≤ pn hd s u f y v) :
    μ ≤ qe hd s u := by
  have hM : 0 < M := lt_of_lt_of_le hm ((hlo _ _).trans (hhi pb (pr hd))); let h := qz hd hs u
  let H := p4 hd s u; have jj : 0 < H := lt_of_lt_of_le zero_lt_one (qo hd hs u)
  have Jb : 0 < qe hd s u := (p7 hd hs u).1
  have K3 : ∀ n : ℕ, ∀ y v, μ ^ n * f y v ≤ (pn hd s u)^[n] f y v := by
    intro n; induction n with
    | zero => intro y v; simp
    | succ n ih =>
      intro y v; rw [iterate_succ_apply']
      calc μ ^ (n + 1) * f y v = μ ^ n * (μ * f y v) := by rw [pow_succ]; ring
        _ ≤ μ ^ n * pn hd s u f y v := mul_le_mul_of_nonneg_left (ku y v) (by positivity)
        _ = pn hd s u (fun a b => μ ^ n * f a b) y v := by rw [zb]
        _ ≤ pn hd s u ((pn hd s u)^[n] f) y v := Qm d hd s u ih y v
  have J1 : ∀ n : ℕ, (μ / qe hd s u) ^ n ≤ H * M / m := fun n => by
    have hfh : ∀ y v, f y v ≤ (H * M) * h y v := fun y v => by
      calc f y v ≤ M := hhi y v
        _ = (H * M) * H⁻¹ := by field_simp
        _ ≤ (H * M) * h y v := mul_le_mul_of_nonneg_left (qy hd hs u y v).1 (by positivity)
    have h1 := we hd s u n hfh pb (pr hd); rw [wr, Pk hd hs u n] at h1
    dsimp only at h1; rw [(p7 hd hs u).2.2.1, mul_one] at h1
    have h2 : μ ^ n ≤ (H * M / m) * qe hd s u ^ n := by
      have h3 : μ ^ n * m ≤ (H * M) * qe hd s u ^ n :=
        (mul_le_mul_of_nonneg_left (hlo _ _) (by positivity)).trans ((K3 n _ _).trans h1)
      have : (H * M / m) * qe hd s u ^ n = ((H * M) * qe hd s u ^ n) / m := by ring
      rw [this]; exact (le_div_iff₀ hm).mpr h3
    rw [div_pow]; exact (div_le_iff₀ (by positivity)).mpr h2
  by_contra hgt; push Not at hgt
  have h1 : 1 < μ / qe hd s u := (one_lt_div Jb).mpr hgt
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt h1).eventually_gt_atTop (H * M / m))
  linarith [J1 n, hn n (le_refl n)]

private theorem Pe {d : ℕ} (hd : 3 ≤ d) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (u1 u2 : ℝ) :
    |log (qe hd s₁ u1) - log (qe hd s₂ u2)| ≤
      (pe d * (pj d ⟨0, by omega⟩ : ℝ) + log (2 * (d : ℝ))) * |s₁ - s₂| + |u1 - u2| := by
  let R := pe d * (pj d ⟨0, by omega⟩ : ℝ) + log (2 * (d : ℝ))
  have Jr : ∀ {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (v w : ℝ),
      qe hd a v ≤ exp (R * |a - b| + |v - w|) * qe hd b w := by
    intro a b ha hb v w; let h := qz hd hb w
    let H := p4 hd b w; have jj : 0 < H := lt_of_lt_of_le zero_lt_one (qo hd hb w)
    refine zo hd ha v (inv_pos.mpr jj) (mul_pos (exp_pos _) (p7 hd hb w).1)
      (fun y p => (qy hd hb w y p).1)
      (fun y p => (qy hd hb w y p).2) (fun y p => ?_)
    have hpt : pn hd a v h y p ≤ exp (R * |a - b| + |v - w|) * pn hd b w h y p := by
      rw [pn, pn, mul_sum]; refine sum_le_sum fun x _ => ?_
      rw [← mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (le_of_lt ((p7 hd hb w).2.1.1 _ _))
      have jc3 : |(pg x.1 : ℝ)| = 1 := by unfold pg; split_ifs <;> simp
      have h1 : |(b - a) * q4 hd x.1 y p| ≤ R * |a - b| := by
        rw [abs_mul, abs_sub_comm b a, mul_comm R]
        exact mul_le_mul_of_nonneg_left (Q8 x.2 p) (abs_nonneg _)
      have h2 : |(w - v) * (pg x.1 : ℝ)| ≤ |v - w| := by rw [abs_mul, jc3, mul_one, abs_sub_comm]
      have jq : (-a * q4 hd x.1 y p - v * (pg x.1 : ℝ)) - (-b * q4 hd x.1 y p - w * (pg x.1 : ℝ)) =
          (b - a) * q4 hd x.1 y p + (w - v) * (pg x.1 : ℝ) := by ring
      linarith [le_abs_self ((b - a) * q4 hd x.1 y p), le_abs_self ((w - v) * (pg x.1 : ℝ))]
    rw [(p7 hd hb w).2.2.2.2] at hpt
    dsimp only at hpt; rwa [← mul_assoc] at hpt
  have hl1 := log_le_log (p7 hd hs₁ u1).1 (Jr hs₁ hs₂ u1 u2)
  rw [Real.log_mul (ne_of_gt (exp_pos _)) (ne_of_gt (p7 hd hs₂ u2).1), log_exp] at hl1
  have hl2 := log_le_log (p7 hd hs₂ u2).1 (Jr hs₂ hs₁ u2 u1)
  rw [Real.log_mul (ne_of_gt (exp_pos _)) (ne_of_gt (p7 hd hs₁ u1).1),
    log_exp, abs_sub_comm s₂ s₁, abs_sub_comm u2 u1] at hl2
  rw [abs_le]; constructor <;> linarith

private theorem wf {d : ℕ} (hd : 3 ≤ d) {s : ℝ} (hs : 0 < s) (u : ℝ) (b : Bool) :
    2 * exp (-s * (pe d * (p0 d hd (false, b) : ℝ)) -
      u * (if b then (1 : ℝ) else -1)) ≤ qe hd s u := by
  let q := exp (-s * (pe d * (p0 d hd (false, b) : ℝ)) - u * (if b then (1 : ℝ) else -1))
  have hq : 0 < q := exp_pos _
  have J4 : ∀ (a : Bool) (y : qf) (hxy : (a, b) ≠ pk y) (v : z5 d hd y),
      q ≤ exp (-s * q4 hd (a, b) y v - u * (pg (a, b) : ℝ)) := by
    intro a y hxy v; apply Real.exp_le_exp.mpr; have hrb := (P3 hd hxy v).2
    have jbn : p0 d hd (a, b) = p0 d hd (false, b) := rfl
    have jc3 : (pg (a, b) : ℝ) = if b then 1 else -1 := by cases b <;> simp [pg]
    rw [jbn] at hrb; rw [jc3]; nlinarith
  have jdh : ∀ (y : qf), y.2 = b → ∀ (f : q7 d hd) (c : ℝ),
      (∀ z w, 0 ≤ f z w) → (∀ a w, c ≤ f (a, b) w) →
      ∀ v, 2 * q * c ≤ pn hd s u f y v := by
    intro y hyb f c hf0 hfc v
    have jib : (false, b) ≠ pk y := by
      rcases y with ⟨ay, by'⟩; dsimp only at hyb; subst hyb; cases by' <;> simp [pk]
    have ja3 : (true, b) ≠ pk y := by
      rcases y with ⟨ay, by'⟩; dsimp only at hyb; subst hyb; cases by' <;> simp [pk]
    let x1 : {x : qf // x ≠ pk y} := ⟨(false, b), jib⟩
    let x2 : {x : qf // x ≠ pk y} := ⟨(true, b), ja3⟩
    have joc : x1 ≠ x2 := fun h => by have := congrArg (fun z => z.1.1) h; simp [x1, x2] at this
    have jbi : ∑ x ∈ ({x1, x2} : Finset {x : qf // x ≠ pk y}),
        exp (-s * q4 hd x.1 y v - u * (pg x.1 : ℝ)) * f x.1 (pq x.1 y x.2 v) ≤ pn hd s u f y v :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun _ _ => mem_univ _)
        fun _ _ _ => mul_nonneg (by positivity) (hf0 _ _)
    rw [Finset.sum_pair joc] at jbi
    have h1 : q * c ≤ exp (-s * q4 hd x1.1 y v - u * (pg x1.1 : ℝ)) *
        f x1.1 (pq x1.1 y x1.2 v) := by
      rcases le_or_gt 0 c with hc0 | hc0
      · exact mul_le_mul (J4 false y jib v) (hfc false _) hc0 (by positivity)
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hq) (le_of_lt hc0))
          (mul_nonneg (by positivity) (hf0 _ _))
    have h2 : q * c ≤ exp (-s * q4 hd x2.1 y v - u * (pg x2.1 : ℝ)) *
        f x2.1 (pq x2.1 y x2.2 v) := by
      rcases le_or_gt 0 c with hc0 | hc0
      · exact mul_le_mul (J4 true y ja3 v) (hfc true _) hc0 (by positivity)
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hq) (le_of_lt hc0))
          (mul_nonneg (by positivity) (hf0 _ _))
    linarith
  let g : q7 d hd := fun y _ => if y.2 = b then 1 else 1 / 2
  have ku : ∀ y v, (2 * q) * g y v ≤ pn hd s u g y v := by
    intro y v; by_cases hyb : y.2 = b
    · have := jdh y hyb g 1 (fun z _ => by dsimp [g]; split_ifs <;> norm_num)
        (fun a _ => by simp [g]) v
      simpa [g, hyb] using this
    · have hne : (!y.1, b) ≠ pk y := by
        intro heq; have := congrArg Prod.fst heq; cases y.1 <;> simp [pk] at this
      have hg0 : ∀ z w, 0 ≤ g z w := fun z _ => by dsimp only [g]; split_ifs <;> norm_num
      have Jv := Qd (s := s) (u := u) hg0 hne v
      have hg1 : g (!y.1, b) (pq (!y.1, b) y hne v) = 1 := by simp [g]
      have hgy : (2 * q) * g y v = q := by simp [g, hyb]; ring
      rw [hgy]; exact (J4 (!y.1) y hne v).trans (by rwa [hg1, mul_one] at Jv)
  exact Pa hd hs u (m := 1 / 2) (M := 1) (by norm_num)
    (by positivity) (fun y _ => by dsimp [g]; split_ifs <;> norm_num)
    (fun y _ => by dsimp [g]; split_ifs <;> norm_num) ku

private theorem Q2 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 60 := by
  rw [Real.exp_eq_exp_ℝ, exp_eq_tsum (𝕂 := ℝ)]
  dsimp only
  have jt : Summable fun n : ℕ => (n.factorial : ℝ)⁻¹ • x ^ n := by
    simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial x
  rw [← jt.sum_add_tsum_nat_add 5]
  have jna : ∑ i ∈ range 5, (i.factorial : ℝ)⁻¹ • x ^ i =
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
    simp [sum_range_succ, Nat.factorial, smul_eq_mul]; ring
  have ki : ∀ k : ℕ, 120 * (2 : ℝ) ^ k ≤ ((k + 5).factorial : ℝ) := by
    intro k; induction k with
    | zero => norm_num [Nat.factorial]
    | succ k ih =>
      rw [pow_succ, show k + 1 + 5 = (k + 5) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      have : (2 : ℝ) ≤ ((k + 5 + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 6 by omega)
      nlinarith
  have jge : ∀ k : ℕ, ((((k + 5).factorial : ℝ)⁻¹) • x ^ (k + 5)) ≤
      (x ^ 5 / 120) * (1 / 2 : ℝ) ^ k := fun k => by
    simp only [smul_eq_mul]
    have hp : x ^ (k + 5) ≤ x ^ 5 := by
      rw [pow_add, mul_comm]; exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx0 hx1)
    have hi : (((k + 5).factorial : ℝ)⁻¹) ≤ (1 / 120 : ℝ) * (1 / 2 : ℝ) ^ k := by
      have h1 : ((120 * (2 : ℝ) ^ k)⁻¹) = (1 / 120 : ℝ) * (1 / 2 : ℝ) ^ k := by
        rw [mul_inv, ← inv_pow]; ring
      rw [← h1]; exact inv_anti₀ (by positivity) (ki k)
    calc (((k + 5).factorial : ℝ)⁻¹) * x ^ (k + 5)
        ≤ ((1 / 120 : ℝ) * (1 / 2 : ℝ) ^ k) * x ^ 5 :=
          mul_le_mul hi hp (by positivity) (by positivity)
      _ = (x ^ 5 / 120) * (1 / 2 : ℝ) ^ k := by ring
  have Ke : (∑' k : ℕ, (((k + 5).factorial : ℝ)⁻¹) • x ^ (k + 5)) ≤ x ^ 5 / 60 := by
    calc (∑' k : ℕ, (((k + 5).factorial : ℝ)⁻¹) • x ^ (k + 5))
        ≤ ∑' k : ℕ, (x ^ 5 / 120) * (1 / 2 : ℝ) ^ k :=
          (jt.comp_injective (add_left_injective 5)).tsum_le_tsum jge
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      _ = (x ^ 5 / 120) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
      _ = x ^ 5 / 60 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  rw [jna]; linarith

private theorem Zn : log 3 < 11 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.sum_le_exp_of_nonneg (x := (11 / 10 : ℝ)) (by norm_num) 6
  simp only [sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h; norm_num at h; linarith

private theorem Wr : (1 / 2 : ℝ) < log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Q2 (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num); linarith

private theorem Z1 : (43 / 100 : ℝ) < exp (-(83 / 100 : ℝ)) := by
  have h := Q2 (x := (83 / 100 : ℝ)) (by norm_num) (by norm_num)
  have hlt : exp (83 / 100 : ℝ) < 100 / 43 := by linarith
  rw [exp_neg]; have := inv_strictAnti₀ (exp_pos (83 / 100 : ℝ)) hlt
  norm_num at this; exact this

private theorem Zw : (22 / 100 : ℝ) < exp (-(151 / 100 : ℝ)) := by
  have h := Q2 (x := (151 / 200 : ℝ)) (by norm_num) (by norm_num)
  have h1 : exp (151 / 200 : ℝ) < 213 / 100 := by linarith
  have h2 : exp (151 / 100 : ℝ) < 100 / 22 := by
    have hsq : exp (151 / 100 : ℝ) = exp (151 / 200 : ℝ) ^ 2 := by
      rw [sq, ← exp_add]; congr 1; norm_num
    rw [hsq]; have := pow_lt_pow_left₀ h1 (le_of_lt (exp_pos _)) (by norm_num : 2 ≠ 0)
    linarith
  rw [exp_neg]; have := inv_strictAnti₀ (exp_pos (151 / 100 : ℝ)) h2
  linarith

private noncomputable def wv {d : ℕ} (hd : 3 ≤ d) : ℝ := 2 * (log 3 + 3 / 100) /
    (((pj d ⟨0, by omega⟩ : ℝ) + (-(pj d ⟨d - 1, by omega⟩) : ℝ)) * pe d)

private theorem Z9 {d : ℕ} (hd : 3 ≤ d) :
    0 < wv hd ∧
    (∃ u0 : ℝ, qe hd (wv hd) u0 < 1) ∧
    (∀ s : ℝ, 0 < s → s ≤ wv hd → ∀ u : ℝ, 0 ≤ u → 1 < qe hd s u) := by
  let L := pe d; have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have jfg : 0 < log (4 * (d : ℝ)) := log_pos (by linarith)
  have j5 : 0 < L := by dsimp [L, pe]; positivity
  let ap : ℝ := (pj d ⟨0, by omega⟩ : ℝ); let am : ℝ := (-(pj d ⟨d - 1, by omega⟩) : ℝ)
  let M : ℝ := (3 : ℝ) ^ (d - 2)
  have hM3 : 3 ≤ M := by
    calc (3 : ℝ) = (3 : ℝ) ^ 1 := (pow_one 3).symm
      _ ≤ (3 : ℝ) ^ (d - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have jjf : 7 * M ≤ ap ∧ ap < 8 * M := by
    have h0 := zh hd
    have hS0 : (0 : ℤ) ≤ ∑ k ∈ range (d - 3), (3 : ℤ) ^ k := sum_nonneg fun _ _ => by positivity
    have hS1 : ∑ k ∈ range (d - 3), (3 : ℤ) ^ k < (3 : ℤ) ^ (d - 2) :=
      (Zx (d - 3)).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    have hlo : 7 * (3 : ℤ) ^ (d - 2) ≤ pj d ⟨0, by omega⟩ := by linarith
    have hhi : pj d ⟨0, by omega⟩ < 8 * (3 : ℤ) ^ (d - 2) := by linarith
    have hlo' : ((7 * (3 : ℤ) ^ (d - 2) : ℤ) : ℝ) ≤ (pj d ⟨0, by omega⟩ : ℝ) := Int.cast_le.mpr hlo
    have hhi' : (pj d ⟨0, by omega⟩ : ℝ) < ((8 * (3 : ℤ) ^ (d - 2) : ℤ) : ℝ) := Int.cast_lt.mpr hhi
    exact ⟨by simpa [ap, M] using hlo', by simpa [ap, M] using hhi'⟩
  have jp5 : am = 4 * M := by
    have hl := zt hd
    have h1 : ((-(pj d ⟨d - 1, by omega⟩) : ℤ) : ℝ) = ((4 * (3 : ℤ) ^ (d - 2) : ℤ) : ℝ) := by
      exact_mod_cast (show -(pj d ⟨d - 1, by omega⟩) = 4 * (3 : ℤ) ^ (d - 2) by linarith)
    simpa [am, M] using h1
  have jol : 0 < ap := by linarith
  have jon : 0 < am := by linarith
  have Jd : 0 < ap + am := by linarith
  have jll : 0 < log 3 := log_pos (by norm_num); have jo1 : log 3 < 11 / 10 := Zn; let s0 := wv hd
  have Jx : 0 < s0 := div_pos (by linarith) (by positivity)
  refine ⟨Jx, ?_, ?_⟩
  · let t₀ : ℝ := -((ap - am) / 2) * L
    refine ⟨s0 * t₀, ?_⟩
    have jom : s0 * log (2 * (d : ℝ)) ≤ 1 / 100 := by
      have Km : log (2 * (d : ℝ)) ≤ log (4 * (d : ℝ)) := log_le_log (by positivity) (by linarith)
      have j7 : (33 : ℝ) ≤ ap + am := by linarith
      calc s0 * log (2 * (d : ℝ))
          ≤ (2 * (11 / 10 + 3 / 100) / ((33 : ℝ) * (100 * 3 * log (4 * (d : ℝ))))) *
              log (4 * (d : ℝ)) := by
            refine mul_le_mul ?_ Km (le_of_lt (log_pos (by linarith))) (by positivity)
            dsimp [s0, wv, ap, am, L, pe]
            exact div_le_div₀ (by positivity) (by linarith) (by positivity)
              (mul_le_mul j7 (by nlinarith) (by positivity) (by positivity))
        _ = 226 / 990000 := by
            have : log (4 * (d : ℝ)) ≠ 0 := ne_of_gt jfg
            field_simp; norm_num
        _ ≤ 1 / 100 := by norm_num
    have jq : ∀ y v, pn hd s0 (s0 * t₀) (fun _ _ => 1) y v ≤ exp (-1 / 50) * 1 := by
      intro y v
      have J4 : ∀ x : {x : qf // x ≠ pk y},
          exp (-s0 * q4 hd x.1 y v - (s0 * t₀) * (pg x.1 : ℝ)) * 1 ≤
          (1 / 3 : ℝ) * exp (-1 / 50) := fun x => by
        rw [mul_one]
        have jou : L * (p0 d hd x.1 : ℝ) + t₀ * (pg x.1 : ℝ) = ((ap + am) / 2) * L := by
          rcases x.1 with ⟨ax, bx⟩
          cases bx
          · simp only [p0, pg, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
            dsimp only [am, t₀]; ring
          · simp only [p0, pg, ↓reduceIte, Int.cast_one]
            dsimp only [ap, t₀]; ring
        have hrb := (P3 hd x.2 v).1
        have k4 : -s0 * q4 hd x.1 y v - (s0 * t₀) * (pg x.1 : ℝ) ≤ -log 3 - 1 / 50 := by
          have h1 : -s0 * q4 hd x.1 y v - (s0 * t₀) * (pg x.1 : ℝ) ≤
              -s0 * (((ap + am) / 2) * L) + s0 * log (2 * (d : ℝ)) := by
            have : s0 * (((ap + am) / 2) * L - log (2 * (d : ℝ))) ≤
                s0 * (q4 hd x.1 y v + t₀ * (pg x.1 : ℝ)) :=
              mul_le_mul_of_nonneg_left (by change L * _ - _ ≤ _ at hrb; linarith) (le_of_lt Jx)
            linarith
          have h2 : s0 * (((ap + am) / 2) * L) = log 3 + 3 / 100 := by
            have Jy : s0 = 2 * (log 3 + 3 / 100) / ((ap + am) * L) := by simp [s0, wv, ap, am, L]
            have jo3 : ap + am ≠ 0 := ne_of_gt Jd; have jn3 : L ≠ 0 := ne_of_gt j5
            rw [Jy]; field_simp
          linarith
        calc exp (-s0 * q4 hd x.1 y v - (s0 * t₀) * (pg x.1 : ℝ))
            ≤ exp (-log 3 - 1 / 50) := Real.exp_le_exp.mpr k4
          _ = (1 / 3 : ℝ) * exp (-1 / 50) := by
              rw [show -log 3 - (1 / 50 : ℝ) = -log 3 + (-1 / 50) by ring,
                exp_add, exp_neg, exp_log (by norm_num), one_div]
      have jkx : Fintype.card {x : qf // x ≠ pk y} = 3 := by
        have h1 : (Finset.univ.filter (fun x : qf => x ≠ pk y)) =
            Finset.univ.erase (pk y) := by ext x; simp
        have h4 : Fintype.card qf = 4 := by change Fintype.card (Bool × Bool) = 4; simp
        rw [Fintype.card_subtype, h1, Finset.card_erase_of_mem (mem_univ _), card_univ, h4]
      calc pn hd s0 (s0 * t₀) (fun _ _ => 1) y v
          ≤ ∑ _x : {x : qf // x ≠ pk y}, (1 / 3 : ℝ) * exp (-1 / 50) := sum_le_sum fun x _ => J4 x
        _ = exp (-1 / 50) * 1 := by simp only [sum_const, card_univ, jkx, nsmul_eq_mul]; ring
    have hle := zo hd Jx (s0 * t₀) zero_lt_one (by positivity)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl) jq
    exact lt_of_le_of_lt hle (Real.exp_lt_one_iff.mpr (by norm_num))
  · intro s hs hss0 u hu
    have hxm : (43 / 100 : ℝ) ≤ exp (-s * (L * am)) := by
      have h1 : s * (L * am) ≤ 83 / 100 := by
        have h2 : s0 * (L * am) = (2 * am / (ap + am)) * (log 3 + 3 / 100) := by
          have Jy : s0 = 2 * (log 3 + 3 / 100) / ((ap + am) * L) := by simp [s0, wv, ap, am, L]
          have : ap + am ≠ 0 := ne_of_gt Jd; have : L ≠ 0 := ne_of_gt j5; rw [Jy]; field_simp
        have Jn : 2 * am / (ap + am) ≤ 8 / 11 := by rw [div_le_div_iff₀ Jd (by norm_num)]; linarith
        calc s * (L * am) ≤ s0 * (L * am) := mul_le_mul_of_nonneg_right hss0 (by positivity)
          _ ≤ (8 / 11 : ℝ) * (11 / 10 + 3 / 100) := by
              rw [h2]; exact mul_le_mul Jn (by linarith) (by linarith) (by norm_num)
          _ ≤ 83 / 100 := by norm_num
      exact (le_of_lt Z1).trans (Real.exp_le_exp.mpr (by linarith))
    have hxp : (22 / 100 : ℝ) ≤ exp (-s * (L * ap)) := by
      have h1 : s * (L * ap) ≤ 151 / 100 := by
        have h2 : s0 * (L * ap) = (2 * ap / (ap + am)) * (log 3 + 3 / 100) := by
          have Jy : s0 = 2 * (log 3 + 3 / 100) / ((ap + am) * L) := by simp [s0, wv, ap, am, L]
          have : ap + am ≠ 0 := ne_of_gt Jd; have : L ≠ 0 := ne_of_gt j5; rw [Jy]; field_simp
        have Jn : 2 * ap / (ap + am) ≤ 4 / 3 := by rw [div_le_div_iff₀ Jd (by norm_num)]; linarith
        calc s * (L * ap) ≤ s0 * (L * ap) := mul_le_mul_of_nonneg_right hss0 (by positivity)
          _ ≤ (4 / 3 : ℝ) * (11 / 10 + 3 / 100) := by
              rw [h2]; exact mul_le_mul Jn (by linarith) (by linarith) (by norm_num)
          _ ≤ 151 / 100 := by norm_num
      exact (le_of_lt Zw).trans (Real.exp_le_exp.mpr (by linarith))
    have job : ∀ (α μ : ℝ), 0 < α → α ≤ 1 → 0 < μ →
        μ * α ≤ 2 * ((22 / 100 : ℝ) * exp (-u)) * α + (43 / 100 : ℝ) * exp u →
        μ ≤ ((22 / 100 : ℝ) * exp (-u)) * α + 2 * ((43 / 100 : ℝ) * exp u) →
        μ ≤ qe hd s u := by
      intro α μ hα hα1 hμ htrue hfalse; let f : q7 d hd := fun y _ => if y.2 then α else 1
      have hkp : ∀ (a : Bool) (y : qf) (hxy : (a, true) ≠ pk y) (v : z5 d hd y),
          (22 / 100 : ℝ) * exp (-u) ≤ exp (-s * q4 hd (a, true) y v - u * (pg (a, true) : ℝ)) := by
        intro a y hxy v; have hrb := (P3 hd hxy v).2
        have : exp (-s * (L * ap)) * exp (-u) ≤
            exp (-s * q4 hd (a, true) y v - u * (pg (a, true) : ℝ)) := by
          rw [← exp_add]; apply Real.exp_le_exp.mpr
          simp only [p0, ↓reduceIte, pg, Int.cast_one, mul_one] at hrb ⊢
          change q4 hd (a, true) y v ≤ L * ap at hrb; nlinarith
        exact (mul_le_mul_of_nonneg_right hxp (by positivity)).trans this
      have hkm : ∀ (a : Bool) (y : qf) (hxy : (a, false) ≠ pk y) (v : z5 d hd y),
          (43 / 100 : ℝ) * exp u ≤ exp (-s * q4 hd (a, false) y v - u * (pg (a, false) : ℝ)) := by
        intro a y hxy v; have hrb := (P3 hd hxy v).2
        have : exp (-s * (L * am)) * exp u ≤
            exp (-s * q4 hd (a, false) y v - u * (pg (a, false) : ℝ)) := by
          rw [← exp_add]; apply Real.exp_le_exp.mpr
          simp only [p0, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, pg, Int.cast_one] at hrb ⊢
          change q4 hd (a, false) y v ≤ L * am at hrb; nlinarith
        exact (mul_le_mul_of_nonneg_right hxm (by positivity)).trans this
      refine Pa hd hs u (f := f) (m := α) (M := 1) hα hμ
        (fun y _ => by dsimp only [f]; split_ifs <;> linarith)
        (fun y _ => by dsimp only [f]; split_ifs <;> linarith) fun y v => ?_
      rcases y with ⟨ay, by'⟩
      cases by'
      · have jff : (false, false) ≠ pk (ay, false) := by simp [pk]
        have jeb : (true, false) ≠ pk (ay, false) := by simp [pk]
        have jfl : (!ay, true) ≠ pk (ay, false) := by cases ay <;> simp [pk]
        let x1 : {x : qf // x ≠ pk (ay, false)} := ⟨(false, false), jff⟩
        let x2 : {x : qf // x ≠ pk (ay, false)} := ⟨(true, false), jeb⟩
        let x3 : {x : qf // x ≠ pk (ay, false)} := ⟨(!ay, true), jfl⟩
        have jq : ({x1, x2, x3} : Finset _) ⊆ Finset.univ := fun _ _ => mem_univ _
        have j7 := Finset.sum_le_sum_of_subset_of_nonneg jq
          (f := fun x : {x : qf // x ≠ pk (ay, false)} =>
            exp (-s * q4 hd x.1 (ay, false) v - u * (pg x.1 : ℝ)) *
              f x.1 (pq x.1 (ay, false) x.2 v))
          fun _ _ _ => mul_nonneg (by positivity) (by dsimp [f]; split_ifs <;> linarith)
        have h12 : x1 ≠ x2 := fun h => by have := congrArg (·.1.1) h; simp [x1, x2] at this
        have h13 : x1 ≠ x3 := fun h => by have := congrArg (·.1.2) h; simp [x1, x3] at this
        have h23 : x2 ≠ x3 := fun h => by have := congrArg (·.1.2) h; simp [x2, x3] at this
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at j7
        have ht1 := hkm false (ay, false) jff v; have ht2 := hkm true (ay, false) jeb v
        have ht3 := mul_le_mul_of_nonneg_right (hkp (!ay) (ay, false) jfl v) (le_of_lt hα)
        simp only [f, Bool.false_eq_true, ↓reduceIte, mul_one, x1, x2, x3] at j7 ⊢
        exact (by linarith : μ ≤ _).trans j7
      · have jff : (false, true) ≠ pk (ay, true) := by simp [pk]
        have jeb : (true, true) ≠ pk (ay, true) := by simp [pk]
        have jfl : (!ay, false) ≠ pk (ay, true) := by cases ay <;> simp [pk]
        let x1 : {x : qf // x ≠ pk (ay, true)} := ⟨(false, true), jff⟩
        let x2 : {x : qf // x ≠ pk (ay, true)} := ⟨(true, true), jeb⟩
        let x3 : {x : qf // x ≠ pk (ay, true)} := ⟨(!ay, false), jfl⟩
        have jq : ({x1, x2, x3} : Finset _) ⊆ Finset.univ := fun _ _ => mem_univ _
        have j7 := Finset.sum_le_sum_of_subset_of_nonneg jq
          (f := fun x : {x : qf // x ≠ pk (ay, true)} =>
            exp (-s * q4 hd x.1 (ay, true) v - u * (pg x.1 : ℝ)) * f x.1 (pq x.1 (ay, true) x.2 v))
          fun _ _ _ => mul_nonneg (by positivity) (by dsimp [f]; split_ifs <;> linarith)
        have h12 : x1 ≠ x2 := fun h => by have := congrArg (·.1.1) h; simp [x1, x2] at this
        have h13 : x1 ≠ x3 := fun h => by have := congrArg (·.1.2) h; simp [x1, x3] at this
        have h23 : x2 ≠ x3 := fun h => by have := congrArg (·.1.2) h; simp [x2, x3] at this
        rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at j7
        have ht1 := mul_le_mul_of_nonneg_right (hkp false (ay, true) jff v) (le_of_lt hα)
        have ht2 := mul_le_mul_of_nonneg_right (hkp true (ay, true) jeb v) (le_of_lt hα)
        have ht3 := hkm (!ay) (ay, true) jfl v
        simp only [f, Bool.false_eq_true, ↓reduceIte, mul_one, x1, x2, x3] at j7 ⊢
        exact (by linarith : μ * α ≤ _).trans j7
    have jf0 : exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith); by_cases hu5 : (1 / 5 : ℝ) ≤ u
    · have heu : (6 / 5 : ℝ) ≤ exp u := by linarith [add_one_le_exp u]
      have hge := job ((1 / 2 : ℝ) * exp (-u)) (101 / 100) (by positivity)
        (by linarith) (by norm_num) (by
          linarith [sq_nonneg (exp (-u))]) (by
          have : (0 : ℝ) ≤ exp (-u) ^ 2 := sq_nonneg _
          nlinarith)
      linarith
    · push Not at hu5
      have heu : 1 + u ≤ exp u := by linarith [add_one_le_exp u]
      have henu : 1 - u ≤ exp (-u) := by linarith [add_one_le_exp (-u)]
      have he2nu : 1 - 2 * u ≤ exp (-u) ^ 2 := by
        calc 1 - 2 * u ≤ (1 - u) ^ 2 := by linarith [sq_nonneg u]
          _ ≤ exp (-u) ^ 2 := pow_le_pow_left₀ (by linarith) henu 2
      have hge := job ((7 / 10 : ℝ) * exp (-u)) (101 / 100) (by positivity)
        (by linarith) (by norm_num) (by
          have h1 : (101 / 100 : ℝ) * ((7 / 10 : ℝ) * exp (-u)) ≤ 707 / 1000 := by linarith
          nlinarith) (by nlinarith)
      linarith

private theorem W6 {d : ℕ} (hd : 3 ≤ d) :
    ∃ δ u : ℝ, 0 < δ ∧ u < 0 ∧ qe hd δ u = 1 ∧ (∀ u' : ℝ, 1 ≤ qe hd δ u') ∧
      (∀ (x y : qf), x ≠ pk y → ∀ v : z5 d hd y,
        4 * pe d ≤ q4 hd x y v + (u / δ) * (pg x : ℝ)) := by
  obtain ⟨hs₀, ⟨u0, jkn⟩, hpos_u⟩ := Z9 hd
  let L := pe d; have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have jfg : 0 < log (4 * (d : ℝ)) := log_pos (by linarith)
  have j5 : 0 < L := by dsimp [L, pe]; positivity
  let R := L * (pj d ⟨0, by omega⟩ : ℝ) + log (2 * (d : ℝ))
  have jep : 0 < R := by
    have := Q8 (qk pb) (pr hd); have jic : 0 < log (2 * (d : ℝ)) := log_pos (by linarith)
    have hap0 : (0 : ℝ) ≤ (pj d ⟨0, by omega⟩ : ℝ) := by
      have h0 := zh hd; have h1 : (1 : ℤ) ≤ (3 : ℤ) ^ (d - 2) := one_le_pow₀ (by norm_num)
      have h2 : (0 : ℤ) ≤ ∑ k ∈ range (d - 3), (3 : ℤ) ^ k := sum_nonneg fun _ _ => by positivity
      exact_mod_cast (show (0 : ℤ) ≤ pj d ⟨0, by omega⟩ by linarith)
    dsimp [R]; positivity
  let U : ℝ := max (|u0| + 1) (wv hd * R + 1); have joz : 0 < U := by positivity
  have jjm : ∀ s : ℝ, 0 < s → s ≤ wv hd → ∀ u : ℝ, U < |u| → 2 ≤ qe hd s u := by
    intro s hs hss0 u hu
    have hUR : wv hd * R < |u| := lt_of_le_of_lt
      (by dsimp [U]; linarith [le_max_right (|u0| + 1) (wv hd * R + 1)]) hu
    have jcx : ∀ b : Bool, L * (p0 d hd (false, b) : ℝ) ≤ R := fun b => by
      have jic : 0 < log (2 * (d : ℝ)) := log_pos (by linarith)
      have hM : (1 : ℤ) ≤ (3 : ℤ) ^ (d - 2) := one_le_pow₀ (by norm_num)
      have hS : (0 : ℤ) ≤ ∑ k ∈ range (d - 3), (3 : ℤ) ^ k := sum_nonneg fun _ _ => by positivity
      have h0 := zh hd; have hl := zt hd
      have hle : (p0 d hd (false, b) : ℝ) ≤ (pj d ⟨0, by omega⟩ : ℝ) := by
        cases b
        · simp only [p0, Bool.false_eq_true, ↓reduceIte]
          exact_mod_cast (show -pj d ⟨d - 1, by omega⟩ ≤ pj d ⟨0, by omega⟩ by linarith)
        · simp [p0]
      dsimp [R]; nlinarith
    rcases le_or_gt 0 u with hu0 | hu0
    · have h1 := wf hd hs u false
      simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, sub_neg_eq_add] at h1
      rw [abs_of_nonneg hu0] at hUR
      have h2 : 0 ≤ -s * (L * (p0 d hd (false, false) : ℝ)) + u := by
        have : s * (L * (p0 d hd (false, false) : ℝ)) ≤ wv hd * R := mul_le_mul hss0 (jcx false) (by
            have hl := zt hd; have hM : (1 : ℤ) ≤ (3 : ℤ) ^ (d - 2) := one_le_pow₀ (by norm_num)
            have : (0 : ℝ) ≤ (p0 d hd (false, false) : ℝ) := by
              simp only [p0, Bool.false_eq_true, ↓reduceIte]
              exact_mod_cast (show (0 : ℤ) ≤ -pj d ⟨d - 1, by omega⟩ by linarith)
            positivity) (le_of_lt hs₀)
        linarith
      exact (le_mul_of_one_le_right (by norm_num) (one_le_exp h2)).trans h1
    · have h1 := wf hd hs u true
      simp only [↓reduceIte, mul_one] at h1; rw [abs_of_neg hu0] at hUR
      have h2 : 0 ≤ -s * (L * (p0 d hd (false, true) : ℝ)) - u := by
        have : s * (L * (p0 d hd (false, true) : ℝ)) ≤ wv hd * R := mul_le_mul hss0 (jcx true) (by
            have h0 := zh hd; have hM : (1 : ℤ) ≤ (3 : ℤ) ^ (d - 2) := one_le_pow₀ (by norm_num)
            have hS : (0 : ℤ) ≤ ∑ k ∈ range (d - 3), (3 : ℤ) ^ k :=
              sum_nonneg fun _ _ => by positivity
            have : (0 : ℝ) ≤ (p0 d hd (false, true) : ℝ) := by
              simp only [p0, ↓reduceIte]
              exact_mod_cast (show (0 : ℤ) ≤ pj d ⟨0, by omega⟩ by linarith)
            positivity) (le_of_lt hs₀)
        linarith
      exact (le_mul_of_one_le_right (by norm_num) (one_le_exp h2)).trans h1
  let s₁ : ℝ := min (wv hd / 2) ((1 / 4 : ℝ) / R)
  have Jh : 0 < s₁ := lt_min (by positivity) (by positivity)
  have jkc : s₁ ≤ wv hd := (min_le_left _ _).trans (by linarith)
  have jj3 : ∀ u : ℝ, exp (1 / 4) ≤ qe hd s₁ u := by
    intro u
    have hsR : s₁ * R ≤ 1 / 4 := by
      have : s₁ ≤ (1 / 4 : ℝ) / R := min_le_right _ _
      exact (mul_le_mul_of_nonneg_right this (le_of_lt jep)).trans
        (le_of_eq (div_mul_cancel₀ _ (ne_of_gt jep)))
    have jic : (1 / 2 : ℝ) < log 2 := Wr; rcases le_or_gt 0 u with hu0 | hu0
    · have h1 := wf hd Jh u false
      simp only [Bool.false_eq_true, ↓reduceIte, mul_neg, mul_one, sub_neg_eq_add] at h1
      have hle : L * (p0 d hd (false, false) : ℝ) ≤ R := by
        have hl := zt hd; have h0 := zh hd
        have hM : (1 : ℤ) ≤ (3 : ℤ) ^ (d - 2) := one_le_pow₀ (by norm_num)
        have hS : (0 : ℤ) ≤ ∑ k ∈ range (d - 3), (3 : ℤ) ^ k := sum_nonneg fun _ _ => by positivity
        have jko : 0 < log (2 * (d : ℝ)) := log_pos (by linarith)
        have ht : (p0 d hd (false, false) : ℝ) ≤ (pj d ⟨0, by omega⟩ : ℝ) := by
          simp only [p0, Bool.false_eq_true, ↓reduceIte]
          exact_mod_cast (show -pj d ⟨d - 1, by omega⟩ ≤ pj d ⟨0, by omega⟩ by linarith)
        dsimp [R]; nlinarith
      calc exp (1 / 4)
          ≤ exp (log 2 - s₁ * (L * (p0 d hd (false, false) : ℝ)) + u) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ = 2 * exp (-s₁ * (L * (p0 d hd (false, false) : ℝ)) + u) := by
            rw [show log 2 - s₁ * (L * (p0 d hd (false, false) : ℝ)) + u =
              log 2 + (-s₁ * (L * (p0 d hd (false, false) : ℝ)) + u) by ring,
              exp_add, exp_log (by norm_num)]
        _ ≤ qe hd s₁ u := h1
    · have h1 := wf hd Jh u true
      simp only [↓reduceIte, mul_one] at h1
      have hle : L * (p0 d hd (false, true) : ℝ) ≤ R := by
        have jko : 0 < log (2 * (d : ℝ)) := log_pos (by linarith)
        simp only [p0, ↓reduceIte]; dsimp [R]; linarith
      calc exp (1 / 4)
          ≤ exp (log 2 - s₁ * (L * (p0 d hd (false, true) : ℝ)) - u) :=
            Real.exp_le_exp.mpr (by nlinarith)
        _ = 2 * exp (-s₁ * (L * (p0 d hd (false, true) : ℝ)) - u) := by
            rw [show log 2 - s₁ * (L * (p0 d hd (false, true) : ℝ)) - u =
              log 2 + (-s₁ * (L * (p0 d hd (false, true) : ℝ)) - u) by ring,
              exp_add, exp_log (by norm_num)]
        _ ≤ qe hd s₁ u := h1
  let φ : ℝ → ℝ := fun s => sInf ((fun u => log (qe hd s u)) '' Set.Icc (-U) U)
  have Jj : ∀ {s : ℝ}, 0 < s → Continuous (fun u => log (qe hd s u)) := by
    intro s hs; rw [Metric.continuous_iff]; intro u ε hε
    refine ⟨ε / 2, by positivity, fun u' hu' => ?_⟩
    have hl := Pe hd hs hs u' u; simp only [sub_self, abs_zero, mul_zero, zero_add] at hl
    rw [Real.dist_eq] at hu' ⊢; linarith
  have jhw : ∀ {s : ℝ}, 0 < s → ∃ u ∈ Set.Icc (-U) U, log (qe hd s u) = φ s := by
    intro s hs; have hne : (Set.Icc (-U) U).Nonempty := ⟨0, by linarith, by linarith⟩
    obtain ⟨u, hu, jaw⟩ := isCompact_Icc.exists_isMinOn hne (Jj hs).continuousOn
    refine ⟨u, hu, le_antisymm ?_ (csInf_le (isCompact_Icc.image (Jj hs)).bddBelow ⟨u, hu, rfl⟩)⟩
    exact le_csInf (hne.image _) (by rintro _ ⟨u', hu', rfl⟩; exact jaw hu')
  have hφ_cont : ContinuousOn φ (Set.Icc s₁ (wv hd)) := by
    rw [Metric.continuousOn_iff]; intro s hs ε hε
    refine ⟨ε / (2 * (R + 1)), by positivity, fun s' hs' hss' => ?_⟩
    have ji : 0 < s := lt_of_lt_of_le Jh hs.1; have Kl : 0 < s' := lt_of_lt_of_le Jh hs'.1
    obtain ⟨u1, hu₁, h1⟩ := jhw ji
    obtain ⟨u2, hu₂, h2⟩ := jhw Kl
    have hbd1 : φ s' - φ s ≤ R * |s' - s| := by
      have hle : φ s' ≤ log (qe hd s' u1) :=
        csInf_le (isCompact_Icc.image (Jj Kl)).bddBelow ⟨u1, hu₁, rfl⟩
      have hl := (abs_le.mp (Pe hd Kl ji u1 u1)).2; simp only [sub_self, abs_zero, add_zero] at hl
      linarith
    have hbd2 : φ s - φ s' ≤ R * |s' - s| := by
      have hle : φ s ≤ log (qe hd s u2) :=
        csInf_le (isCompact_Icc.image (Jj ji)).bddBelow ⟨u2, hu₂, rfl⟩
      have hl := (abs_le.mp (Pe hd ji Kl u2 u2)).2
      simp only [sub_self, abs_zero, add_zero, abs_sub_comm s s'] at hl; linarith
    have jex : |s' - s| < ε / (2 * (R + 1)) := by simpa [Real.dist_eq] using hss'
    have hRlt : R * |s' - s| < ε := by
      calc R * |s' - s| ≤ (R + 1) * |s' - s| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < (R + 1) * (ε / (2 * (R + 1))) := mul_lt_mul_of_pos_left jex (by positivity)
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hφ_s1 : 0 < φ s₁ := by
    obtain ⟨u, _, hu⟩ := jhw Jh
    rw [← hu]; have := log_le_log (by positivity) (jj3 u)
    rw [log_exp] at this; linarith
  have hφ_s0 : φ (wv hd) < 0 := by
    have jh7 : u0 ∈ Set.Icc (-U) U := by
      have : |u0| ≤ U := (by linarith : |u0| ≤ |u0| + 1).trans (le_max_left _ _)
      exact abs_le.mp this
    have hle : φ (wv hd) ≤ log (qe hd (wv hd) u0) :=
      csInf_le (isCompact_Icc.image (Jj hs₀)).bddBelow ⟨u0, jh7, rfl⟩
    exact lt_of_le_of_lt hle (Real.log_neg (p7 hd hs₀ u0).1 jkn)
  have jkz : (0 : ℝ) ∈ Set.Icc (φ (wv hd)) (φ s₁) := ⟨le_of_lt hφ_s0, le_of_lt hφ_s1⟩
  obtain ⟨δ, hδ_mem, hφδ⟩ := intermediate_value_Icc' jkc hφ_cont jkz
  have hδ_pos : 0 < δ := lt_of_lt_of_le Jh hδ_mem.1; obtain ⟨u, jp0, jd6⟩ := jhw hδ_pos
  have jin : qe hd δ u = 1 := by
    have := congrArg exp (jd6.trans hφδ); rwa [exp_log (p7 hd hδ_pos u).1, exp_zero] at this
  have jaw : ∀ u' : ℝ, 1 ≤ qe hd δ u' := fun u' => by
    by_cases hU' : |u'| ≤ U
    · have hle : 0 ≤ log (qe hd δ u') := by
        rw [← hφδ]
        exact csInf_le (isCompact_Icc.image (Jj hδ_pos)).bddBelow ⟨u', abs_le.mp hU', rfl⟩
      have := Real.exp_le_exp.mpr hle; rwa [exp_zero, exp_log (p7 hd hδ_pos u').1] at this
    · push Not at hU'
      linarith [jjm δ hδ_pos hδ_mem.2 u' hU']
  have jjt : u < 0 := by
    by_contra hnn; push Not at hnn
    linarith [hpos_u δ hδ_pos hδ_mem.2 u hnn]
  have jdp : ∀ (x y : qf), x ≠ pk y → ∀ v : z5 d hd y,
      4 * L ≤ q4 hd x y v + (u / δ) * (pg x : ℝ) := by
    intro x y hxy v; have hδ_s0 : δ ≤ wv hd := hδ_mem.2
    have j7 : (33 : ℝ) ≤ (pj d ⟨0, by omega⟩ : ℝ) + (-(pj d ⟨d - 1, by omega⟩) : ℝ) := by
      have h0 := zh hd; have hl := zt hd
      have hM : (3 : ℤ) ≤ (3 : ℤ) ^ (d - 2) := by
        calc (3 : ℤ) = (3 : ℤ) ^ 1 := (pow_one 3).symm
          _ ≤ (3 : ℤ) ^ (d - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hS : (0 : ℤ) ≤ ∑ k ∈ range (d - 3), (3 : ℤ) ^ k := sum_nonneg fun _ _ => by positivity
      exact_mod_cast (show (33 : ℤ) ≤ _ by linarith)
    have jji : wv hd ≤ 1 / (10 * L) := by
      have hl3 := Zn
      calc wv hd
          ≤ 2 * (11 / 10 + 3 / 100) / (33 * L) :=
            div_le_div₀ (by positivity) (by linarith) (by positivity)
              (mul_le_mul_of_nonneg_right j7 (le_of_lt j5))
        _ = (226 / 3300 : ℝ) * (1 / L) := by ring
        _ ≤ (1 / 10 : ℝ) * (1 / L) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 1 / (10 * L) := by ring
    have jlm : 5 * L ≤ log 2 / δ := by
      have h1 : (1 / 2 : ℝ) < log 2 := Wr; have hδ_ub : δ ≤ 1 / (10 * L) := hδ_s0.trans jji
      rw [le_div_iff₀ hδ_pos]
      calc 5 * L * δ ≤ 5 * L * (1 / (10 * L)) := mul_le_mul_of_nonneg_left hδ_ub (by positivity)
        _ = 1 / 2 := by have : L ≠ 0 := ne_of_gt j5; field_simp; ring
        _ ≤ log 2 := le_of_lt h1
    have jov : log 2 / δ ≤ L * (p0 d hd x : ℝ) + (u / δ) * (pg x : ℝ) := by
      have h2 := wf hd hδ_pos u x.2; rw [jin] at h2
      have k4 : exp (-δ * (L * (p0 d hd (false, x.2) : ℝ)) -
          u * (if x.2 then (1 : ℝ) else -1)) ≤ (2 : ℝ)⁻¹ := by linarith
      have Km := log_le_log (exp_pos _) k4; rw [log_exp, Real.log_inv] at Km
      have jbn : p0 d hd (false, x.2) = p0 d hd x := rfl
      have jc3 : (if x.2 then (1 : ℝ) else -1) = (pg x : ℝ) := by
        rcases x with ⟨_, b⟩; cases b <;> simp [pg]
      rw [jbn, jc3] at Km; rw [div_le_iff₀ hδ_pos]
      have : (L * (p0 d hd x : ℝ) + (u / δ) * (pg x : ℝ)) * δ =
          δ * (L * (p0 d hd x : ℝ)) + u * (pg x : ℝ) := by
        have : δ ≠ 0 := ne_of_gt hδ_pos; field_simp
      linarith
    have jln : log (2 * (d : ℝ)) ≤ L := by
      have h1 : log (2 * (d : ℝ)) ≤ log (4 * (d : ℝ)) := log_le_log (by positivity) (by linarith)
      dsimp [L, pe]; nlinarith
    have hrb := (P3 hd hxy v).1; change L * (p0 d hd x : ℝ) - log (2 * (d : ℝ)) ≤ q4 hd x y v at hrb
    linarith
  exact ⟨δ, u, hδ_pos, jjt, jin, jaw, jdp⟩

private theorem P0 {d : ℕ} (hd : 3 ≤ d)
    {δ u : ℝ} (hδ : 0 < δ) (hu : u < 0) (jf : qe hd δ u = 1)
    (Kg : ∀ (x y : qf), x ≠ pk y → ∀ v : z5 d hd y, 4 * pe d ≤ q4 hd x y v + (u / δ) * (pg x : ℝ)) :
    let t := u / δ; let Γ := ww hd t
    (convergenceSet (Γ : Set (GLd d))).Nonempty ∧
    convergenceAbscissa (Γ : Set (GLd d)) = δ := by
  intro t Γ; have ja3 : t ≠ 0 := div_ne_zero (ne_of_lt hu) (ne_of_gt hδ)
  let L := pe d
  have j5 : 0 < L := by
    dsimp [L, pe]; have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have : 0 < log (4 * (d : ℝ)) := log_pos (by linarith)
    positivity
  have j3 : ∀ (x y : qf), x ≠ pk y → ∀ v : z5 d hd y, 0 < q4 hd x y v + t * (pg x : ℝ) :=
    fun x y hxy v => lt_of_lt_of_le (by positivity) (Kg x y hxy v)
  let h := qz hd hδ u; let H := p4 hd δ u
  have jj : 0 < H := lt_of_lt_of_le zero_lt_one (qo hd hδ u)
  have jd6 : δ * t = u := mul_div_cancel₀ u (ne_of_gt hδ)
  have jbk : ∀ s : ℝ, δ < s → s ∈ convergenceSet (Γ : Set (GLd d)) := by
    intro s hs; have ji : 0 < s := lt_trans hδ hs
    let ρ := exp (-(s - δ) * (4 * L)); have hρ_pos : 0 < ρ := exp_pos _
    have hρ_lt : ρ < 1 := Real.exp_lt_one_iff.mpr (by
      have : 0 < (s - δ) * (4 * L) := mul_pos (by linarith) (by positivity)
      linarith)
    have jq : ∀ y v, pn hd s (s * t) h y v ≤ ρ * h y v := fun y v => by
      have h1 : pn hd s (s * t) h y v ≤ ρ * pn hd δ u h y v := by
        rw [pn, pn, mul_sum]; refine sum_le_sum fun x _ => ?_
        rw [← mul_assoc, ← exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
          (le_of_lt ((p7 hd hδ u).2.1.1 _ _))
        have hr := Kg x.1 y x.2 v
        have : (s - δ) * (4 * L) ≤ (s - δ) * (q4 hd x.1 y v + t * (pg x.1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hr (by linarith)
        rw [← jd6]; linarith
      rw [(p7 hd hδ u).2.2.2.2] at h1; dsimp only at h1
      rwa [jf, one_mul] at h1
    have K3 : ∀ (n : ℕ) (y : qf) (v : z5 d hd y),
        (pn hd s (s * t))^[n] (fun _ _ => 1) y v ≤ H ^ 2 * ρ ^ n := by
      have kn : ∀ n y v, (pn hd s (s * t))^[n] h y v ≤ ρ ^ n * h y v := by
        intro n; induction n with
        | zero => intro y v; simp
        | succ n ih =>
          intro y v; rw [iterate_succ_apply']
          calc pn hd s (s * t) ((pn hd s (s * t))^[n] h) y v
              ≤ pn hd s (s * t) (fun a b => ρ ^ n * h a b) y v := Qm d hd s (s * t) ih y v
            _ = ρ ^ n * pn hd s (s * t) h y v := by rw [zb]
            _ ≤ ρ ^ n * (ρ * h y v) := mul_le_mul_of_nonneg_left (jq y v) (by positivity)
            _ = ρ ^ (n + 1) * h y v := by rw [pow_succ]; ring
      intro n y v
      have h1h : ∀ a b, (1 : ℝ) ≤ H * h a b := fun a b => by
        have := (qy hd hδ u a b).1
        calc (1 : ℝ) = H * H⁻¹ := (mul_inv_cancel₀ (ne_of_gt jj)).symm
          _ ≤ H * h a b := mul_le_mul_of_nonneg_left this (le_of_lt jj)
      calc (pn hd s (s * t))^[n] (fun _ _ => 1) y v
          ≤ (pn hd s (s * t))^[n] (fun a b => H * h a b) y v := we hd s (s * t) n h1h y v
        _ = H * (pn hd s (s * t))^[n] h y v := by rw [wr]
        _ ≤ H * (ρ ^ n * H) := mul_le_mul_of_nonneg_left
            ((kn n y v).trans (mul_le_mul_of_nonneg_left
              (qy hd hδ u y v).2 (by positivity))) (le_of_lt jj)
        _ = H ^ 2 * ρ ^ n := by ring
    let idx := Σ n : ℕ, Σ y : qf, p9 y n
    let Φ : idx → (Γ : Set (GLd d)) := fun ⟨_, _, w⟩ => ⟨w8 hd t (ph w).reverse, Qb d hd t _⟩
    have jfy : Surjective Φ := fun ⟨g, hg⟩ => by
      have hg' : g ∈ (zw hd t).range := by rwa [Qz]
      obtain ⟨f, rfl⟩ := hg'
      let w := f.toWord.reverse; have K8 : Wj w := Ps (Zk f)
      cases hwc : w with
      | nil =>
        refine ⟨⟨0, pb, PUnit.unit⟩, Subtype.ext ?_⟩
        change w8 hd t [] = zw hd t f; rw [zl]
        have : f.toWord = [] := by have := congrArg List.reverse hwc; simpa [w] using this
        simp [this]
      | cons x rest =>
        rw [hwc] at K8; have jc5 : zf x (x :: rest) := ⟨qk x, K8⟩
        refine ⟨⟨(x :: rest).length, x, W8 (x :: rest) jc5⟩, Subtype.ext ?_⟩
        change w8 hd t (ph (W8 (x :: rest) jc5)).reverse = zw hd t f
        rw [zl, Wm, ← hwc, List.reverse_reverse]
    let j9 : ↥(Γ : Set (GLd d)) → ENNReal := fun x => ofReal (frobNorm x.1 ^ (-s))
    have jgs : poincareSeries (Γ : Set (GLd d)) s ≤ ∑' i : idx, j9 (Φ i) := by
      choose sec hsec using jfy
      have hinj : Injective sec := Function.RightInverse.injective hsec; unfold poincareSeries
      calc ∑' x : ↥(Γ : Set (GLd d)), j9 x
          = ∑' x : ↥(Γ : Set (GLd d)), (j9 ∘ Φ) (sec x) :=
            tsum_congr fun x => by change j9 x = j9 (Φ (sec x)); rw [hsec]
        _ ≤ ∑' i : idx, j9 (Φ i) := ENNReal.tsum_comp_le_tsum_of_injective hinj (j9 ∘ Φ)
    have Ku : ∀ (n : ℕ) (y : qf) (w : p9 y n), j9 (Φ ⟨n, y, w⟩) ≤ ofReal
          (exp (-s * qs hd (ph w) y (ps w) (qm hd y) - (s * t) * (pu (ph w) : ℝ))) := by
      intro n y w; apply ofReal_le_ofReal; have hlo := (w5 t (ps w) (qm hd y)).1
      rw [rpow_neg (le_of_lt (wm (by omega) _))]
      have h1 := inv_anti₀ (rpow_pos_of_pos (exp_pos _) s)
        (rpow_le_rpow (le_of_lt (exp_pos _)) hlo (le_of_lt ji))
      rw [← rpow_neg (le_of_lt (exp_pos _)), ← exp_mul] at h1; refine h1.trans (le_of_eq ?_)
      congr 1; ring
    have jj6 : ∀ n : ℕ, (∑' p : (Σ y : qf, p9 y n), j9 (Φ ⟨n, p.1, p.2⟩)) ≤
        ofReal (4 * H ^ 2 * ρ ^ n) := fun n => by
      rw [tsum_eq_sum (f := fun p : Σ y : qf, p9 y n => j9 (Φ ⟨n, p.1, p.2⟩))
          (s := Finset.univ) (fun x hx => absurd (mem_univ x) hx),
        Fintype.sum_sigma (f := fun p : Σ y : qf, p9 y n => j9 (Φ ⟨n, p.1, p.2⟩))]
      calc ∑ y : qf, ∑ w : p9 y n, j9 (Φ ⟨n, y, w⟩)
          ≤ ∑ y : qf, ∑ w : p9 y n, ofReal (exp (-s * qs hd (ph w) y (ps w)
                  (qm hd y) - (s * t) * (pu (ph w) : ℝ))) :=
            sum_le_sum fun y _ => sum_le_sum fun w _ => Ku n y w
        _ = ∑ y : qf, ofReal ((pn hd s (s * t))^[n] (fun _ _ => 1) y (qm hd y)) := by
            refine sum_congr rfl fun y _ => ?_
            rw [Qr, ofReal_sum_of_nonneg fun _ _ => le_of_lt (exp_pos _)]
        _ ≤ ∑ _y : qf, ofReal (H ^ 2 * ρ ^ n) := sum_le_sum fun y _ => ofReal_le_ofReal (K3 n y _)
        _ = ofReal (4 * H ^ 2 * ρ ^ n) := by
            have Kc : Fintype.card qf = 4 := by change Fintype.card (Bool × Bool) = 4; simp
            rw [sum_const, card_univ, Kc, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
            exact congrArg ofReal (by norm_num; ring)
    have jft : Summable (fun n : ℕ => 4 * H ^ 2 * ρ ^ n) :=
      (summable_geometric_of_lt_one (le_of_lt hρ_pos) hρ_lt).mul_left (4 * H ^ 2)
    change poincareSeries (Γ : Set (GLd d)) s < ⊤
    have jhl : (∑' i : idx, j9 (Φ i)) ≤ ofReal (∑' n : ℕ, 4 * H ^ 2 * ρ ^ n) := by
      dsimp only [idx]; rw [tsum_sigma']
      exact (tsum_le_tsum jj6).trans (le_of_eq
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) jft).symm)
    exact lt_of_le_of_lt (jgs.trans jhl) ENNReal.ofReal_lt_top
  have jct : ∀ s : ℝ, s ∈ convergenceSet (Γ : Set (GLd d)) → δ ≤ s := by
    intro s hs; have ji : 0 < s := zr (by omega) Γ (z6 hd ja3) hs
    by_contra hlt; push Not at hlt
    let q := exp ((δ - s) * (4 * L))
    have jo9 : 1 < q := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) (by positivity))
    have ku : ∀ y v, q * h y v ≤ pn hd s (s * t) h y v := fun y v => by
      have h1 : q * pn hd δ u h y v ≤ pn hd s (s * t) h y v := by
        rw [pn, pn, mul_sum]; refine sum_le_sum fun x _ => ?_
        rw [← mul_assoc, ← exp_add]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
          (le_of_lt ((p7 hd hδ u).2.1.1 _ _))
        have hr := Kg x.1 y x.2 v
        have : (δ - s) * (4 * L) ≤ (δ - s) * (q4 hd x.1 y v + t * (pg x.1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hr (by linarith)
        rw [← jd6]; linarith
      rw [(p7 hd hδ u).2.2.2.2] at h1; dsimp only at h1
      rwa [jf, one_mul] at h1
    have K3 : ∀ n : ℕ, H⁻¹ * q ^ n ≤ (pn hd s (s * t))^[n] (fun _ _ => 1) pb (pr hd) := by
      have kn : ∀ n y v, q ^ n * h y v ≤ (pn hd s (s * t))^[n] h y v := by
        intro n; induction n with
        | zero => intro y v; simp
        | succ n ih =>
          intro y v; rw [iterate_succ_apply']
          calc q ^ (n + 1) * h y v = q ^ n * (q * h y v) := by rw [pow_succ]; ring
            _ ≤ q ^ n * pn hd s (s * t) h y v := mul_le_mul_of_nonneg_left (ku y v) (by positivity)
            _ = pn hd s (s * t) (fun a b => q ^ n * h a b) y v := by rw [zb]
            _ ≤ pn hd s (s * t) ((pn hd s (s * t))^[n] h) y v := Qm d hd s (s * t) ih y v
      intro n
      have hh1 : ∀ a b, H⁻¹ * h a b ≤ (1 : ℝ) := fun a b => by
        calc H⁻¹ * h a b ≤ H⁻¹ * H := mul_le_mul_of_nonneg_left (qy hd hδ u a b).2 (by positivity)
          _ = 1 := inv_mul_cancel₀ (ne_of_gt jj)
      have h1 := we hd s (s * t) n hh1 pb (pr hd); rw [wr] at h1; have h2 := kn n pb (pr hd)
      change q ^ n * qz hd hδ u pb (pr hd) ≤ _ at h2; rw [(p7 hd hδ u).2.2.1, mul_one] at h2
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
    let c0 : ℝ := (4 * (d : ℝ) * sqrt (d : ℝ)) ^ (-s)
    have jgm : 0 < c0 := rpow_pos_of_pos (by positivity) (-s)
    have jdf : ∀ n : ℕ, ofReal (c0 * H⁻¹ * q ^ n) ≤
          poincareSeries (Γ : Set (GLd d)) s := fun n => by
      let emb : p9 pb n ↪ ↥(Γ : Set (GLd d)) := ⟨fun w => ⟨w8 hd t (ph w).reverse, Qb d hd t _⟩,
          fun w₁ w₂ heq => Pp (Pg hd j3 (Pm (ps w₁)) (Pm (ps w₂)) (congrArg Subtype.val heq))⟩
      have jao : ∑ x ∈ Finset.univ.map emb, ofReal (frobNorm x.1 ^ (-s)) ≤
          poincareSeries (Γ : Set (GLd d)) s :=
        sum_le_tsum (Finset.univ.map emb)
      rw [Finset.sum_map] at jao; refine le_trans ?_ jao
      calc ofReal (c0 * H⁻¹ * q ^ n)
          ≤ ofReal (c0 * (pn hd s (s * t))^[n] (fun _ _ => 1) pb (pr hd)) := ofReal_le_ofReal (by
              have := mul_le_mul_of_nonneg_left (K3 n) (le_of_lt jgm); linarith)
        _ = ∑ w : p9 pb n, ofReal (c0 * exp (-s * qs hd (ph w) pb (ps w)
                (pr hd) - (s * t) * (pu (ph w) : ℝ))) := by
            rw [Qr, mul_sum, ofReal_sum_of_nonneg fun _ _ => by positivity]
        _ ≤ ∑ w : p9 pb n, ofReal (frobNorm (emb w).1 ^ (-s)) := by
            refine sum_le_sum fun w _ => ofReal_le_ofReal ?_
            have hhi := (w5 t (ps w) (pr hd)).2; have j4 : 0 < frobNorm (emb w).1 := wm (by omega) _
            have h1 : ((4 * (d : ℝ) * sqrt (d : ℝ)) * exp (qs hd (ph w) pb (ps w)
                  (pr hd) + t * (pu (ph w) : ℝ))) ^ (-s) ≤
                frobNorm (emb w).1 ^ (-s) := by
              rw [rpow_neg (by positivity), rpow_neg (le_of_lt j4)]
              exact inv_anti₀ (rpow_pos_of_pos j4 s) (rpow_le_rpow (le_of_lt j4) hhi (le_of_lt ji))
            refine le_trans (le_of_eq ?_) h1
            rw [mul_rpow (by positivity) (by positivity), ← exp_mul]
            dsimp [c0]; congr 2; ring
    let T := (poincareSeries (Γ : Set (GLd d)) s).toReal
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp
      ((tendsto_pow_atTop_atTop_of_one_lt jo9).eventually_gt_atTop ((T + 1) / (c0 * H⁻¹)))
    have h1 := toReal_mono (ne_of_lt hs) (jdf n); rw [toReal_ofReal (by positivity)] at h1
    have h2 := (div_lt_iff₀ (show 0 < c0 * H⁻¹ by positivity)).mp (hn n (le_refl n))
    linarith
  have hne : (convergenceSet (Γ : Set (GLd d))).Nonempty := ⟨δ + 1, jbk (δ + 1) (by linarith)⟩
  refine ⟨hne, le_antisymm ?_ (le_csInf hne jct)⟩
  by_contra hgt; push Not at hgt
  let s := (δ + convergenceAbscissa (Γ : Set (GLd d))) / 2
  have jkl := jbk s (by dsimp [s]; linarith)
  have hle : convergenceAbscissa (Γ : Set (GLd d)) ≤ s := csInf_le ⟨δ, fun _ hx => jct _ hx⟩ jkl
  dsimp [s] at hle; linarith

private abbrev qa (d : ℕ) (hd : 3 ≤ d) := ∀ y : qf, z5 d hd y → ℂ

private def pl {d : ℕ} {hd : 3 ≤ d} (f : qa d hd) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ (∀ y v, ‖f y v‖ ≤ A) ∧ (∀ y v w, ‖f y v - f y w‖ ≤ B * po v w)

private noncomputable def zc {d : ℕ} {hd : 3 ≤ d} (f : qa d hd) : ℝ :=
  sInf {A : ℝ | 0 ≤ A ∧ ∀ y v, ‖f y v‖ ≤ A}

private noncomputable def wj {d : ℕ} {hd : 3 ≤ d} (f : qa d hd) : ℝ :=
  sInf {B : ℝ | 0 ≤ B ∧ ∀ y v w, ‖f y v - f y w‖ ≤ B * po v w}

private noncomputable def pf {d : ℕ} {hd : 3 ≤ d} (f : qa d hd) : ℝ := zc f + wj f

private theorem Px {d : ℕ} {hd : 3 ≤ d} {f : qa d hd} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ y v, ‖f y v‖ ≤ A) : zc f ≤ A :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hA, h⟩

private theorem Pl {d : ℕ} {hd : 3 ≤ d} {f : qa d hd} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ y v w, ‖f y v - f y w‖ ≤ B * po v w) : wj f ≤ B :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hB, h⟩

private theorem q1 {d : ℕ} {hd : 3 ≤ d} (f : qa d hd) : 0 ≤ zc f := sInf_nonneg fun _ hx => hx.1

private theorem qi {d : ℕ} {hd : 3 ≤ d} (f : qa d hd) : 0 ≤ wj f := sInf_nonneg fun _ hx => hx.1

private theorem qd {d : ℕ} {hd : 3 ≤ d} (f : qa d hd) : 0 ≤ pf f := add_nonneg (q1 f) (qi f)

private theorem pz {d : ℕ} {hd : 3 ≤ d} {f : qa d hd} (hf : pl f)
    (y : qf) (v : z5 d hd y) : ‖f y v‖ ≤ zc f := by
  obtain ⟨A, _, hA0, _, hA, _⟩ := hf
  exact le_csInf ⟨A, hA0, hA⟩ fun _ hx => hx.2 y v

private theorem wb {d : ℕ} {hd : 3 ≤ d} {f : qa d hd} (hf : pl f)
    (y : qf) (v w : z5 d hd y) : ‖f y v - f y w‖ ≤ wj f * po v w := by
  obtain ⟨_, B, _, hB0, _, hB⟩ := hf
  by_cases hr : po v w = 0
  · rw [hr, mul_zero]; simpa [hr, mul_zero] using hB y v w
  · have jfu : 0 < po v w := lt_of_le_of_ne (p6 v w) (Ne.symm hr)
    rw [← div_le_iff₀ jfu]
    exact le_csInf ⟨B, hB0, hB⟩ fun _ hx => (div_le_iff₀ jfu).mpr (hx.2 y v w)

private theorem qh {d : ℕ} {hd : 3 ≤ d} (f : qa d hd) : zc f ≤ pf f := le_add_of_nonneg_right (qi f)

private theorem P8 {d : ℕ} {hd : 3 ≤ d} (f : qa d hd) : wj f ≤ pf f := le_add_of_nonneg_left (q1 f)

private theorem pd {d : ℕ} {hd : 3 ≤ d} (c : ℂ) :
    pl (d := d) (hd := hd) (fun _ _ => c) :=
  ⟨‖c‖, 0, norm_nonneg c, le_rfl, fun _ _ => le_rfl, fun _ _ _ => by simp⟩

private theorem wl {d : ℕ} {hd : 3 ≤ d} (c : ℂ) :
    pf (d := d) (hd := hd) (fun _ _ => c) = ‖c‖ := by
  have h1 : zc (d := d) (hd := hd) (fun _ _ => c) = ‖c‖ :=
    le_antisymm (Px (norm_nonneg c) fun _ _ => le_rfl) (pz (pd c) pb (pr hd))
  have h2 : wj (d := d) (hd := hd) (fun _ _ => c) = 0 :=
    le_antisymm (Pl le_rfl fun _ _ _ => by simp) (qi _)
  rw [pf, h1, h2, add_zero]

private theorem qr {d : ℕ} {hd : 3 ≤ d} {f g : qa d hd} (hf : pl f) (hg : pl g) :
    pl (fun y v => f y v + g y v) ∧ pf (fun y v => f y v + g y v) ≤ pf f + pf g := by
  have ku : ∀ y v, ‖f y v + g y v‖ ≤ zc f + zc g := fun y v =>
    (norm_add_le _ _).trans (add_le_add (pz hf y v) (pz hg y v))
  have ky : ∀ y v w, ‖(f y v + g y v) - (f y w + g y w)‖ ≤ (wj f + wj g) * po v w := fun y v w => by
    rw [show (f y v + g y v) - (f y w + g y w) = (f y v - f y w) + (g y v - g y w) by ring,
      add_mul]
    exact (norm_add_le _ _).trans (add_le_add (wb hf y v w) (wb hg y v w))
  refine ⟨⟨_, _, add_nonneg (q1 f) (q1 g), add_nonneg (qi f) (qi g), ku, ky⟩, ?_⟩
  have h1 := Px (add_nonneg (q1 f) (q1 g)) ku; have h2 := Pl (add_nonneg (qi f) (qi g)) ky
  unfold pf; linarith

private theorem pp {d : ℕ} {hd : 3 ≤ d} (c : ℂ) {f : qa d hd} (hf : pl f) :
    pl (fun y v => c * f y v) ∧ pf (fun y v => c * f y v) ≤ ‖c‖ * pf f := by
  have ku : ∀ y v, ‖c * f y v‖ ≤ ‖c‖ * zc f := fun y v => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (pz hf y v) (norm_nonneg c)
  have ky : ∀ y v w, ‖c * f y v - c * f y w‖ ≤ (‖c‖ * wj f) * po v w := fun y v w => by
    rw [← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (wb hf y v w) (norm_nonneg c)
  refine ⟨⟨_, _, mul_nonneg (norm_nonneg c) (q1 f), mul_nonneg (norm_nonneg c) (qi f), ku, ky⟩, ?_⟩
  have h1 := Px (mul_nonneg (norm_nonneg c) (q1 f)) ku
  have h2 := Pl (mul_nonneg (norm_nonneg c) (qi f)) ky; unfold pf; linarith

private theorem pm {d : ℕ} {hd : 3 ≤ d} {f g : qa d hd} (hf : pl f) (hg : pl g) :
    pl (fun y v => f y v - g y v) ∧ pf (fun y v => f y v - g y v) ≤ pf f + pf g := by
  obtain ⟨hng, ji6⟩ := pp (-1 : ℂ) hg
  rw [norm_neg, norm_one, one_mul] at ji6; obtain ⟨jdb, jer⟩ := qr hf hng
  have heq : (fun y v => f y v + (-1 : ℂ) * g y v) = fun y v => f y v - g y v := by funext y v; ring
  rw [heq] at jdb jer; exact ⟨jdb, jer.trans (add_le_add_right ji6 _)⟩

private theorem Q9 {d : ℕ} {hd : 3 ≤ d} {F : ℕ → qa d hd}
    (hF : ∀ n, pl (F n)) (jt : Summable fun n => pf (F n)) :
    (∀ y v, Summable fun n => F n y v) ∧
    pl (fun y v => ∑' n, F n y v) ∧
    pf (fun y v => ∑' n, F n y v) ≤ ∑' n, pf (F n) := by
  have hpt : ∀ y v, Summable fun n => F n y v := fun y v =>
    Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => (pz (hF n) y v).trans (qh _)) jt)
  let S : ℝ := ∑' n, pf (F n); have hS0 : 0 ≤ S := tsum_nonneg fun n => qd (F n)
  have ku : ∀ y v, ‖∑' n, F n y v‖ ≤ ∑' n, zc (F n) := fun y v => by
    have hs1 : Summable fun n => zc (F n) :=
      Summable.of_nonneg_of_le (fun n => q1 (F n)) (fun n => qh _) jt
    have hs2 : Summable fun n => ‖F n y v‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => pz (hF n) y v) hs1
    exact (norm_tsum_le_tsum_norm hs2).trans (hs2.tsum_le_tsum (fun n => pz (hF n) y v) hs1)
  have ky : ∀ y v w, ‖(∑' n, F n y v) - (∑' n, F n y w)‖ ≤
      (∑' n, wj (F n)) * po v w := fun y v w => by
    have hs1 : Summable fun n => wj (F n) :=
      Summable.of_nonneg_of_le (fun n => qi (F n)) (fun n => P8 _) jt
    have hs2 : Summable fun n => ‖F n y v - F n y w‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => wb (hF n) y v w)
        (hs1.mul_right (po v w))
    rw [← Summable.tsum_sub (hpt y v) (hpt y w), ← tsum_mul_right]
    exact (norm_tsum_le_tsum_norm hs2).trans
      (hs2.tsum_le_tsum (fun n => wb (hF n) y v w) (hs1.mul_right _))
  have jo5 : Summable fun n => zc (F n) :=
    Summable.of_nonneg_of_le (fun n => q1 (F n)) (fun n => qh _) jt
  have jj8 : Summable fun n => wj (F n) :=
    Summable.of_nonneg_of_le (fun n => qi (F n)) (fun n => P8 _) jt
  have hA0 : 0 ≤ ∑' n, zc (F n) := tsum_nonneg fun n => q1 (F n)
  have hB0 : 0 ≤ ∑' n, wj (F n) := tsum_nonneg fun n => qi (F n)
  refine ⟨hpt, ⟨_, _, hA0, hB0, ku, ky⟩, ?_⟩
  calc pf (fun y v => ∑' n, F n y v)
      ≤ (∑' n, zc (F n)) + (∑' n, wj (F n)) := add_le_add (Px hA0 ku) (Pl hB0 ky)
    _ = ∑' n, pf (F n) := (Summable.tsum_add jo5 jj8).symm

private theorem Wq {d : ℕ} {hd : 3 ≤ d} {F : ℕ → qa d hd} (hF : ∀ n, pl (F n)) {B : ℝ} (_hB : 0 ≤ B)
    (jo : ∀ n, pf (fun y v => F (n + 1) y v - F n y v) ≤ B * (1 / 2 : ℝ) ^ n) :
    ∃ g : qa d hd, pl g ∧ Tendsto (fun n => pf (fun y v => F n y v - g y v)) atTop (nhds 0) ∧
      pf (fun y v => g y v - F 0 y v) ≤ 2 * B := by
  let D : ℕ → qa d hd := fun n y v => F (n + 1) y v - F n y v
  have hD : ∀ n, pl (D n) := fun n => (pm (hF (n + 1)) (hF n)).1
  have hsD : Summable fun n => pf (D n) := Summable.of_nonneg_of_le (fun n => qd (D n)) jo
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B)
  obtain ⟨hpt, jm9, jky⟩ := Q9 hD hsD
  let g : qa d hd := fun y v => F 0 y v + ∑' n, D n y v
  have hg : pl g := (qr (hF 0) jm9).1
  have jgy : (fun y v => g y v - F 0 y v) = fun y v => ∑' n, D n y v := by
    funext y v; dsimp [g]; ring
  have ji0 : pf (fun y v => g y v - F 0 y v) ≤ 2 * B := by
    rw [jgy]
    calc pf (fun y v => ∑' n, D n y v) ≤ ∑' n, pf (D n) := jky
      _ ≤ ∑' n, B * (1 / 2 : ℝ) ^ n := hsD.tsum_le_tsum jo
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B)
      _ = 2 * B := by rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have jel : ∀ N : ℕ, (fun y v => F N y v - g y v) =
      fun y v => (-1 : ℂ) * ∑' k, D (k + N) y v := fun N => by
    funext y v
    have jis : ∑ i ∈ range N, D i y v = F N y v - F 0 y v := by
      induction N with
      | zero => simp
      | succ n ih => rw [sum_range_succ, ih]; dsimp [D]; ring
    have hsp := (hpt y v).sum_add_tsum_nat_add N; rw [jis] at hsp; dsimp [g]; rw [← hsp]; ring
  have jeo : ∀ N : ℕ, pf (fun y v => F N y v - g y v) ≤ 2 * B * (1 / 2 : ℝ) ^ N := fun N => by
      have hsN : Summable fun k => pf (D (k + N)) := hsD.comp_injective (add_left_injective N)
      obtain ⟨_, jls, jkm⟩ := Q9 (fun k => hD (k + N)) hsN
      rw [jel N]
      calc pf (fun y v => (-1 : ℂ) * ∑' k, D (k + N) y v)
          ≤ ‖(-1 : ℂ)‖ * pf (fun y v => ∑' k, D (k + N) y v) := (pp (-1) jls).2
        _ ≤ ∑' k, pf (D (k + N)) := by simpa using jkm
        _ ≤ ∑' k, (B * (1 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ k := hsN.tsum_le_tsum (fun k => by
              calc pf (D (k + N)) ≤ B * (1 / 2 : ℝ) ^ (k + N) := jo (k + N)
                _ = (B * (1 / 2 : ℝ) ^ N) * (1 / 2 : ℝ) ^ k := by rw [pow_add]; ring)
              ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
        _ = 2 * B * (1 / 2 : ℝ) ^ N := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have kq : Tendsto (fun N => pf (fun y v => F N y v - g y v))
      atTop (nhds 0) :=
    squeeze_zero (fun _ => qd _) jeo
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (2 * B))
  exact ⟨g, hg, kq, ji0⟩

private noncomputable def py {d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ : 0 < δ) (u : ℝ)
    (x y : qf) (hxy : x ≠ pk y) (v : z5 d hd y) : ℝ :=
  (qz hd hδ u y v)⁻¹ * exp (-δ * q4 hd x y v - u * (pg x : ℝ)) * qz hd hδ u x (pq x y hxy v)

private noncomputable def Qn {d : ℕ} (hd : 3 ≤ d) (δ u : ℝ) : ℝ :=
  (p4 hd δ u)⁻¹ ^ 2 * exp (-zi hd δ u)

private noncomputable def Pu (d : ℕ) (_hd : 3 ≤ d) (δ _u : ℝ) : ℝ := 10 * (d : ℝ) * δ * exp (6 * δ)

private theorem Pv {d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ : 0 < δ) (u : ℝ) (jf : qe hd δ u = 1) :
    0 < Qn hd δ u ∧
    0 < Pu d hd δ u ∧
    (∀ (y : qf) (v : z5 d hd y), ∑ x : {x : qf // x ≠ pk y}, py hd hδ u x.1 y x.2 v = 1) ∧
    (∀ (x y : qf) (hxy : x ≠ pk y) (v : z5 d hd y),
      Qn hd δ u ≤ py hd hδ u x y hxy v ∧ py hd hδ u x y hxy v ≤ 1) ∧
    (∀ (x y : qf) (hxy : x ≠ pk y) (v w : z5 d hd y),
      |py hd hδ u x y hxy v - py hd hδ u x y hxy w| ≤ Pu d hd δ u * po v w) := by
  let h := qz hd hδ u; let H := p4 hd δ u
  have jj : 0 < H := lt_of_lt_of_le zero_lt_one (qo hd hδ u)
  obtain ⟨_, jd, _, _, je3⟩ := p7 hd hδ u
  have Kq : ∀ y v, ∑ x : {x : qf // x ≠ pk y}, py hd hδ u x.1 y x.2 v = 1 := by
    intro y v; have hev := congrFun (congrFun je3 y) v
    rw [jf, one_mul] at hev
    have jmt : ∑ x : {x : qf // x ≠ pk y}, py hd hδ u x.1 y x.2 v =
        (h y v)⁻¹ * pn hd δ u h y v := by
      rw [pn, mul_sum]; exact sum_congr rfl fun x _ => by dsimp [py, h]; ring
    rw [jmt, hev, inv_mul_cancel₀ (ne_of_gt (jd.1 y v))]
  have jeg : ∀ x y hxy v, 0 < py hd hδ u x y hxy v := fun x y hxy v => by
    unfold py; exact mul_pos (mul_pos (inv_pos.mpr (jd.1 y v)) (exp_pos _)) (jd.1 x _)
  have hbd : ∀ x y hxy v, Qn hd δ u ≤ py hd hδ u x y hxy v ∧ py hd hδ u x y hxy v ≤ 1 := by
    intro x y hxy v; refine ⟨?_, ?_⟩
    · have kw : H⁻¹ ≤ (h y v)⁻¹ := inv_anti₀ (jd.1 y v) (qy hd hδ u y v).2
      have hlo := (qy hd hδ u x (pq x y hxy v)).1; have hk := (zu hd δ u hxy v).1
      calc Qn hd δ u = H⁻¹ * exp (-zi hd δ u) * H⁻¹ := by unfold Qn; ring
        _ ≤ (h y v)⁻¹ * exp (-δ * q4 hd x y v - u * (pg x : ℝ)) * h x (pq x y hxy v) := mul_le_mul
              (mul_le_mul kw hk (by positivity) (inv_nonneg.mpr (le_of_lt (jd.1 y v))))
              hlo (inv_nonneg.mpr (le_of_lt jj))
              (mul_nonneg (inv_nonneg.mpr (le_of_lt (jd.1 y v))) (by positivity))
    · have := single_le_sum (f := fun z : {z : qf // z ≠ pk y} => py hd hδ u z.1 y z.2 v)
        (fun z _ => le_of_lt (jeg z.1 y z.2 v)) (mem_univ ⟨x, hxy⟩)
      rwa [Kq y v] at this
  have jjw : ∀ x y hxy (a b : z5 d hd y), py hd hδ u x y hxy a ≤
        exp (6 * (d : ℝ) * δ * po a b) * py hd hδ u x y hxy b := by
    intro x y hxy a b
    have h1 : (h y a)⁻¹ ≤ exp (3 * (d : ℝ) * δ * po a b) * (h y b)⁻¹ := by
      have hc := jd.2 y b a; rw [z4] at hc; have j8 := jd.1 y a; have jb6 := jd.1 y b
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ j8 jb6, one_mul]; linarith
    have h2 : exp (-δ * q4 hd x y a - u * (pg x : ℝ)) ≤ exp (2 * (d : ℝ) * δ * po a b) *
          exp (-δ * q4 hd x y b - u * (pg x : ℝ)) := by
      rw [← exp_add]; apply Real.exp_le_exp.mpr; have hl := (abs_le.mp (W2 hd hxy a b)).1
      have : δ * (q4 hd x y b - q4 hd x y a) ≤ δ * (2 * (d : ℝ) * po a b) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ)
      linarith
    have h3 : h x (pq x y hxy a) ≤ exp ((d : ℝ) * δ * po a b) * h x (pq x y hxy b) := by
      refine (jd.2 x _ _).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
        (le_of_lt (jd.1 x _)))
      have hc := zz hxy a b; have hdδ : 0 < (d : ℝ) * δ := by positivity
      calc 3 * (d : ℝ) * δ * po (pq x y hxy a) (pq x y hxy b)
          ≤ 3 * (d : ℝ) * δ * ((1 / 4 : ℝ) * po a b) := mul_le_mul_of_nonneg_left hc (by positivity)
        _ ≤ (d : ℝ) * δ * po a b := by linarith [mul_nonneg (le_of_lt hdδ) (p6 a b)]
    calc py hd hδ u x y hxy a
        ≤ (exp (3 * (d : ℝ) * δ * po a b) * (h y b)⁻¹) * (exp (2 * (d : ℝ) * δ * po a b) *
            exp (-δ * q4 hd x y b - u * (pg x : ℝ))) *
          (exp ((d : ℝ) * δ * po a b) * h x (pq x y hxy b)) :=
          mul_le_mul (mul_le_mul h1 h2 (by positivity)
              (mul_nonneg (by positivity) (inv_nonneg.mpr (le_of_lt (jd.1 y b)))))
            h3 (le_of_lt (jd.1 x _))
            (mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (le_of_lt (jd.1 y b))))
              (by positivity))
      _ = exp (6 * (d : ℝ) * δ * po a b) * py hd hδ u x y hxy b := by
          have : exp (3 * (d : ℝ) * δ * po a b) * exp (2 * (d : ℝ) * δ * po a b) *
              exp ((d : ℝ) * δ * po a b) =
              exp (6 * (d : ℝ) * δ * po a b) := by
            rw [← exp_add, ← exp_add]; congr 1; ring
          unfold py; change _ = _ * ((h y b)⁻¹ * _ * _); rw [← this]; ring
  have jjh : ∀ x y hxy v w, |py hd hδ u x y hxy v - py hd hδ u x y hxy w| ≤
        Pu d hd δ u * po v w := by
    intro x y hxy v w
    have Jr : ∀ a b : z5 d hd y, py hd hδ u x y hxy a - py hd hδ u x y hxy b ≤
          Pu d hd δ u * po a b := fun a b => by
      let r := po a b; have hr0 : 0 ≤ r := p6 a b
      have h6r : 6 * (d : ℝ) * δ * r ≤ 6 * δ := by
        have := mul_le_mul_of_nonneg_left (za a b) (show 0 ≤ 6 * (d : ℝ) * δ by positivity)
        have heq : 6 * (d : ℝ) * δ * (1 / (d : ℝ)) = 6 * δ := by
          have : (d : ℝ) ≠ 0 := by positivity
          field_simp
        rwa [heq] at this
      have jbx : exp (6 * (d : ℝ) * δ * r) - 1 ≤ Pu d hd δ u * r := by
        have h1 : 1 - 6 * (d : ℝ) * δ * r ≤ exp (-(6 * (d : ℝ) * δ * r)) := by
          linarith [add_one_le_exp (-(6 * (d : ℝ) * δ * r))]
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt (exp_pos (6 * (d : ℝ) * δ * r)))
        rw [mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero] at h2
        have h3 : exp (6 * (d : ℝ) * δ * r) * (6 * (d : ℝ) * δ * r) ≤ Pu d hd δ u * r := by
          calc exp (6 * (d : ℝ) * δ * r) * (6 * (d : ℝ) * δ * r)
              ≤ exp (6 * δ) * (6 * (d : ℝ) * δ * r) :=
                mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h6r) (by positivity)
            _ ≤ Pu d hd δ u * r := by
                unfold Pu; have : 0 ≤ (d : ℝ) * δ * exp (6 * δ) * r := by positivity
                linarith
        linarith
      calc py hd hδ u x y hxy a - py hd hδ u x y hxy b
          ≤ (exp (6 * (d : ℝ) * δ * r) - 1) * py hd hδ u x y hxy b := by linarith [jjw x y hxy a b]
        _ ≤ (Pu d hd δ u * r) * 1 := mul_le_mul jbx (hbd x y hxy b).2 (le_of_lt (jeg x y hxy b))
              (mul_nonneg (by unfold Pu; positivity) (p6 a b))
        _ = Pu d hd δ u * r := mul_one _
    rw [abs_le]; exact ⟨by have := Jr w v; rw [z4] at this; linarith, Jr v w⟩
  exact ⟨by unfold Qn; positivity, by unfold Pu; positivity, Kq, hbd, jjh⟩

private noncomputable def p3 {d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ : 0 < δ) (u : ℝ)
    (c : qf → ℂ) (f : qa d hd) : qa d hd :=
  fun y v => ∑ x : {x : qf // x ≠ pk y},
    (py hd hδ u x.1 y x.2 v : ℂ) * c x.1 * f x.1 (pq x.1 y x.2 v)

private theorem wo {d : ℕ} {hd : 3 ≤ d} {δ : ℝ} (hδ : 0 < δ) (u : ℝ)
    (jf : qe hd δ u = 1) (c : qf → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (hc : ∀ x, ‖c x‖ ≤ B) {f : qa d hd} (hf : pl f) :
    pl (p3 hd hδ u c f) ∧
    zc (p3 hd hδ u c f) ≤ B * zc f ∧
    wj (p3 hd hδ u c f) ≤ B * (4 * Pu d hd δ u * zc f + (1 / 4 : ℝ) * wj f) ∧
    pf (p3 hd hδ u c f) ≤ (4 * Pu d hd δ u + 2) * B * pf f := by
  obtain ⟨_, hpL, Kb, kj, jil⟩ := Pv hd hδ u jf
  have ku : ∀ y v, ‖p3 hd hδ u c f y v‖ ≤ B * zc f := fun y v => by
    calc ‖p3 hd hδ u c f y v‖
        ≤ ∑ x : {x : qf // x ≠ pk y},
            ‖(py hd hδ u x.1 y x.2 v : ℂ) * c x.1 * f x.1 (pq x.1 y x.2 v)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ x : {x : qf // x ≠ pk y}, py hd hδ u x.1 y x.2 v * (B * zc f) := by
          refine sum_le_sum fun x _ => ?_
          have hp0 : 0 ≤ py hd hδ u x.1 y x.2 v :=
            le_trans (by unfold Qn; positivity) (kj x.1 y x.2 v).1
          rw [norm_mul, norm_mul, norm_real, norm_of_nonneg hp0, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (hc x.1) (pz hf _ _) (norm_nonneg _) hB) hp0
      _ = B * zc f := by rw [← sum_mul, Kb y v, one_mul]
  have ky : ∀ y v w, ‖p3 hd hδ u c f y v - p3 hd hδ u c f y w‖ ≤
      (B * (4 * Pu d hd δ u * zc f + (1 / 4 : ℝ) * wj f)) * po v w := fun y v w => by
    have Kc : (Fintype.card {x : qf // x ≠ pk y} : ℝ) ≤ 4 := by
      have h1 : Fintype.card {x : qf // x ≠ pk y} ≤ Fintype.card qf := Fintype.card_subtype_le _
      have h2 : Fintype.card qf = 4 := by change Fintype.card (Bool × Bool) = 4; simp
      exact_mod_cast (h1.trans h2.le)
    rw [p3, p3, ← sum_sub_distrib]; refine (norm_sum_le _ _).trans ?_
    calc ∑ x : {x : qf // x ≠ pk y},
          ‖(py hd hδ u x.1 y x.2 v : ℂ) * c x.1 * f x.1 (pq x.1 y x.2 v) -
            (py hd hδ u x.1 y x.2 w : ℂ) * c x.1 * f x.1 (pq x.1 y x.2 w)‖
        ≤ ∑ x : {x : qf // x ≠ pk y}, (B * Pu d hd δ u * zc f * po v w +
              py hd hδ u x.1 y x.2 w * (B * (1 / 4 : ℝ) * wj f * po v w)) := by
          refine sum_le_sum fun x _ => ?_
          let pv := py hd hδ u x.1 y x.2 v; let pw := py hd hδ u x.1 y x.2 w
          let fv := f x.1 (pq x.1 y x.2 v); let fw := f x.1 (pq x.1 y x.2 w)
          have jlt : 0 ≤ pw := le_trans (by unfold Qn; positivity) (kj x.1 y x.2 w).1
          have hsp : (pv : ℂ) * c x.1 * fv - (pw : ℂ) * c x.1 * fw =
              c x.1 * (((pv - pw : ℝ) : ℂ) * fv) + (pw : ℂ) * (c x.1 * (fv - fw)) := by
            push_cast; ring
          have ht1 : ‖c x.1 * (((pv - pw : ℝ) : ℂ) * fv)‖ ≤ B * Pu d hd δ u * zc f * po v w := by
            rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs]
            calc ‖c x.1‖ * (|pv - pw| * ‖fv‖)
                ≤ B * ((Pu d hd δ u * po v w) * zc f) := mul_le_mul (hc x.1)
                    (mul_le_mul (jil x.1 y x.2 v w) (pz hf _ _)
                      (norm_nonneg _) (mul_nonneg (by unfold Pu; positivity) (p6 v w)))
                    (by positivity) hB
              _ = B * Pu d hd δ u * zc f * po v w := by ring
          have ht2 : ‖(pw : ℂ) * (c x.1 * (fv - fw))‖ ≤ pw * (B * (1 / 4 : ℝ) * wj f * po v w) := by
            rw [norm_mul, norm_mul, norm_real, norm_of_nonneg jlt]
            refine mul_le_mul_of_nonneg_left ?_ jlt
            have hfv : ‖fv - fw‖ ≤ wj f * ((1 / 4 : ℝ) * po v w) := (wb hf _ _ _).trans
                (mul_le_mul_of_nonneg_left (zz x.2 v w) (qi f))
            calc ‖c x.1‖ * ‖fv - fw‖ ≤ B * (wj f * ((1 / 4 : ℝ) * po v w)) :=
                  mul_le_mul (hc x.1) hfv (norm_nonneg _) hB
              _ = B * (1 / 4 : ℝ) * wj f * po v w := by ring
          rw [hsp]; exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
      _ = (Fintype.card {x : qf // x ≠ pk y} : ℝ) * (B * Pu d hd δ u * zc f * po v w) +
          B * (1 / 4 : ℝ) * wj f * po v w := by
          rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_mul, Kb y w, one_mul]
      _ ≤ (B * (4 * Pu d hd δ u * zc f + (1 / 4 : ℝ) * wj f)) * po v w := by
          have : 0 ≤ B * Pu d hd δ u * zc f * po v w :=
            mul_nonneg (mul_nonneg (mul_nonneg hB (le_of_lt hpL)) (q1 f)) (p6 v w)
          nlinarith
  have hA0 : 0 ≤ B * zc f := mul_nonneg hB (q1 f)
  have hB0 : 0 ≤ B * (4 * Pu d hd δ u * zc f + (1 / 4 : ℝ) * wj f) :=
    mul_nonneg hB (add_nonneg (mul_nonneg (by positivity) (q1 f))
      (mul_nonneg (by norm_num) (qi f)))
  have hcs := Px hA0 ku; have hcm := Pl hB0 ky; refine ⟨⟨_, _, hA0, hB0, ku, ky⟩, hcs, hcm, ?_⟩
  unfold pf; have : 0 ≤ B * zc f := hA0
  have : 0 ≤ B * wj f := mul_nonneg hB (qi f)
  linarith [mul_nonneg (le_of_lt hpL) this]

private noncomputable def qj {d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ : 0 < δ) (u : ℝ)
    (z : ℂ) : qa d hd → qa d hd :=
  p3 hd hδ u fun x => Complex.exp (z * (pg x : ℂ))

private noncomputable def Zi {d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    qa d hd → qa d hd :=
  p3 hd hδ u fun x => (pg x : ℂ)

private theorem Qv {d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ : 0 < δ) (u : ℝ) (jf : qe hd δ u = 1) :
    qj hd hδ u 0 (fun _ _ => 1) = fun _ _ => 1 := by
  obtain ⟨_, _, Kb, _, _⟩ := Pv hd hδ u jf
  funext y v; simp only [qj, p3, zero_mul, Complex.exp_zero, mul_one]
  exact_mod_cast Kb y v

private theorem Py {z : ℂ} (hz : ‖z‖ ≤ 1) (x : qf) :
    ‖Complex.exp (z * (pg x : ℂ))‖ ≤ 3 ∧
    ‖Complex.exp (z * (pg x : ℂ)) - 1‖ ≤ 2 * ‖z‖ ∧
    ‖Complex.exp (z * (pg x : ℂ)) - (1 + z * (pg x : ℂ))‖ ≤ ‖z‖ ^ 2 ∧
    ‖Complex.exp (z * (pg x : ℂ)) - (1 + z * (pg x : ℂ) + z ^ 2 / 2)‖ ≤ ‖z‖ ^ 3 := by
  let w := z * (pg x : ℂ); have jjl : ‖(pg x : ℂ)‖ = 1 := by unfold pg; split_ifs <;> simp
  have jgn : (pg x : ℂ) ^ 2 = 1 := by unfold pg; split_ifs <;> simp
  have hw : ‖w‖ = ‖z‖ := by dsimp [w]; rw [norm_mul, jjl, mul_one]
  have jnx : w ^ 2 = z ^ 2 := by dsimp [w]; rw [mul_pow, jgn, mul_one]
  have hw1 : ‖w‖ ≤ 1 := by rwa [hw]
  have Ke : ∀ N : ℕ, 1 ≤ N → ‖Complex.exp w - ∑ k ∈ range N, w ^ k / (k.factorial : ℂ)‖ ≤
        2 * (‖w‖ ^ N / (N.factorial : ℝ)) := by
    intro N hN; let t : ℕ → ℂ := fun k => w ^ k / (k.factorial : ℂ)
    have hst : Summable fun k => ‖t k‖ := by
      refine (Real.summable_pow_div_factorial ‖w‖).congr fun k => ?_
      simp [t]
    have hsp := hst.of_norm.sum_add_tsum_nat_add N
    have kc : Complex.exp w = ∑' k, t k := by
      rw [Complex.exp_eq_exp_ℂ, exp_eq_tsum (𝕂 := ℂ)]
      exact tsum_congr fun k => by simp [t, div_eq_inv_mul, smul_eq_mul]
    have kf : Complex.exp w - ∑ k ∈ range N, t k = ∑' k, t (k + N) := by
      rw [kc, ← hsp, add_sub_cancel_left]
    have ki : ∀ k : ℕ, (N.factorial : ℝ) * (2 : ℝ) ^ k ≤ ((k + N).factorial : ℝ) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, show k + 1 + N = (k + N) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
        have : (2 : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + N + 1 by omega)
        nlinarith
    have hle : ∀ k : ℕ, ‖t (k + N)‖ ≤ (‖w‖ ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := fun k => by
      dsimp [t]; rw [norm_div, norm_pow, Complex.norm_natCast]
      have hp : ‖w‖ ^ (k + N) ≤ ‖w‖ ^ N := by
        rw [pow_add, mul_comm]; exact mul_le_of_le_one_right (by positivity)
          (pow_le_one₀ (norm_nonneg w) hw1)
      have hi : (((k + N).factorial : ℝ)⁻¹) ≤ (N.factorial : ℝ)⁻¹ * (1 / 2 : ℝ) ^ k := by
        have h1 : (((N.factorial : ℝ) * (2 : ℝ) ^ k)⁻¹) =
            (N.factorial : ℝ)⁻¹ * (1 / 2 : ℝ) ^ k := by rw [mul_inv, ← inv_pow]; ring
        rw [← h1]; exact inv_anti₀ (by positivity) (ki k)
      rw [div_eq_mul_inv]
      calc ‖w‖ ^ (k + N) * ((k + N).factorial : ℝ)⁻¹
          ≤ ‖w‖ ^ N * ((N.factorial : ℝ)⁻¹ * (1 / 2 : ℝ) ^ k) :=
            mul_le_mul hp hi (by positivity) (by positivity)
        _ = (‖w‖ ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by ring
    rw [kf]; have hsN := hst.comp_injective (add_left_injective N)
    calc ‖∑' k, t (k + N)‖ ≤ ∑' k, ‖t (k + N)‖ := norm_tsum_le_tsum_norm hsN
      _ ≤ ∑' k, (‖w‖ ^ N / (N.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := hsN.tsum_le_tsum hle
            ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      _ = 2 * (‖w‖ ^ N / (N.factorial : ℝ)) := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have h1 := Ke 1 (by omega)
  simp only [sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    pow_one, Nat.factorial_one, hw] at h1
  have h2 := Ke 2 (by omega)
  simp only [sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial, Nat.cast_one, div_one, hw] at h2
  norm_num at h2; have h3 := Ke 3 (by omega)
  simp only [sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
    Nat.factorial, Nat.cast_one, div_one, hw, jnx] at h3
  norm_num at h3
  have h0 : ‖Complex.exp w‖ ≤ 3 := by
    have := norm_add_le (Complex.exp w - 1) 1
    simp only [sub_add_cancel, norm_one] at this; linarith
  exact ⟨h0, h1, by linarith [sq_nonneg ‖z‖], by linarith [pow_nonneg (norm_nonneg z) 3]⟩

private theorem Wa {d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ : 0 < δ) (u : ℝ) (jf : qe hd δ u = 1) :
    let K := 3 * (4 * Pu d hd δ u + 2)
    0 < K ∧
    (∀ {f}, pl f → pl (Zi hd hδ u f) ∧ pf (Zi hd hδ u f) ≤ K * pf f) ∧
    (∀ {z : ℂ}, ‖z‖ ≤ 1 → ∀ {f}, pl f → pl (qj hd hδ u z f) ∧ pf (qj hd hδ u z f) ≤ K * pf f ∧
      pf (fun y v => qj hd hδ u z f y v - qj hd hδ u 0 f y v) ≤ K * ‖z‖ * pf f ∧
      pf (fun y v => qj hd hδ u z f y v - qj hd hδ u 0 f y v -
        z * Zi hd hδ u f y v) ≤ K * ‖z‖ ^ 2 * pf f ∧
      pf (fun y v => qj hd hδ u z f y v - qj hd hδ u 0 f y v -
        z * Zi hd hδ u f y v - (z ^ 2 / 2) * qj hd hδ u 0 f y v) ≤
        K * ‖z‖ ^ 3 * pf f) := by
  intro K; have hpL := (Pv hd hδ u jf).2.1
  let K0 := 4 * Pu d hd δ u + 2; have hK0 : 0 < K0 := by positivity
  refine ⟨by positivity, fun {f} hf => ?_, fun {z} hz {f} hf => ?_⟩
  · have h := wo hδ u jf (fun x => (pg x : ℂ)) zero_le_one
      (fun x => by unfold pg; split_ifs <;> simp) hf
    exact ⟨h.1, h.2.2.2.trans (by
      have : 0 ≤ K0 * pf f := mul_nonneg (le_of_lt hK0) (qd f)
      change K0 * 1 * pf f ≤ 3 * K0 * pf f; linarith)⟩
  · have hm := wo hδ u jf (fun x => Complex.exp (z * (pg x : ℂ)))
      (by norm_num) (fun x => (Py hz x).1) hf
    have hd1 := wo hδ u jf (fun x => Complex.exp (z * (pg x : ℂ)) - 1) (by positivity)
      (fun x => (Py hz x).2.1) hf
    have hd2 := wo hδ u jf
      (fun x => Complex.exp (z * (pg x : ℂ)) - (1 + z * (pg x : ℂ))) (by positivity)
      (fun x => (Py hz x).2.2.1) hf
    have hd3 := wo hδ u jf
      (fun x => Complex.exp (z * (pg x : ℂ)) - (1 + z * (pg x : ℂ) + z ^ 2 / 2))
      (by positivity) (fun x => (Py hz x).2.2.2) hf
    have heq1 : p3 hd hδ u (fun x => Complex.exp (z * (pg x : ℂ)) - 1) f =
        fun y v => qj hd hδ u z f y v - qj hd hδ u 0 f y v := by
      funext y v; simp only [qj, p3, zero_mul, Complex.exp_zero, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have heq2 : p3 hd hδ u (fun x => Complex.exp (z * (pg x : ℂ)) - (1 + z * (pg x : ℂ))) f =
        fun y v => qj hd hδ u z f y v - qj hd hδ u 0 f y v - z * Zi hd hδ u f y v := by
      funext y v; simp only [qj, Zi, p3, zero_mul, Complex.exp_zero, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have heq3 : p3 hd hδ u (fun x => Complex.exp (z * (pg x : ℂ)) -
          (1 + z * (pg x : ℂ) + z ^ 2 / 2)) f =
        fun y v => qj hd hδ u z f y v - qj hd hδ u 0 f y v -
          z * Zi hd hδ u f y v - (z ^ 2 / 2) * qj hd hδ u 0 f y v := by
      funext y v; simp only [qj, Zi, p3, zero_mul, Complex.exp_zero, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [heq1] at hd1; rw [heq2] at hd2; rw [heq3] at hd3; have hcn : 0 ≤ pf f := qd f
    refine ⟨hm.1, hm.2.2.2.trans (le_of_eq (by dsimp [K]; ring)),
      hd1.2.2.2.trans (by
        have : 0 ≤ K0 * ‖z‖ * pf f := by positivity
        change K0 * (2 * ‖z‖) * pf f ≤ 3 * K0 * ‖z‖ * pf f; linarith),
      hd2.2.2.2.trans (by
        have : 0 ≤ K0 * ‖z‖ ^ 2 * pf f := by positivity
        change K0 * ‖z‖ ^ 2 * pf f ≤ 3 * K0 * ‖z‖ ^ 2 * pf f; linarith),
      hd3.2.2.2.trans (by
        have : 0 ≤ K0 * ‖z‖ ^ 3 * pf f := by positivity
        change K0 * ‖z‖ ^ 3 * pf f ≤ 3 * K0 * ‖z‖ ^ 3 * pf f; linarith)⟩

private theorem q0 {d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ : 0 < δ) (u : ℝ) (z : ℂ) :
    (∀ f g, qj hd hδ u z (fun y v => f y v + g y v) =
      fun y v => qj hd hδ u z f y v + qj hd hδ u z g y v) ∧
    (∀ f g, qj hd hδ u z (fun y v => f y v - g y v) =
      fun y v => qj hd hδ u z f y v - qj hd hδ u z g y v) ∧
    (∀ (c : ℂ) f, qj hd hδ u z (fun y v => c * f y v) = fun y v => c * qj hd hδ u z f y v) := by
  refine ⟨fun f g => ?_, fun f g => ?_, fun c f => ?_⟩ <;> funext y v
  · simp [qj, p3, mul_add, sum_add_distrib]
  · simp [qj, p3, mul_sub, sum_sub_distrib]
  · simp only [qj, p3, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

private theorem pt {d : ℕ} {hd : 3 ≤ d} {δ : ℝ} (hδ : 0 < δ) (u : ℝ)
    (jf : qe hd δ u = 1) {f : qa d hd} (hf : pl f) (n : ℕ) :
    pl ((qj hd hδ u 0)^[n] f) ∧
    zc ((qj hd hδ u 0)^[n] f) ≤ zc f := by
  induction n with
  | zero => exact ⟨hf, le_rfl⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    have h := wo hδ u jf (fun x => Complex.exp (0 * (pg x : ℂ)))
      zero_le_one (fun _ => by simp) ih.1
    exact ⟨h.1, (h.2.1.trans (by rw [one_mul])).trans ih.2⟩

private theorem Zh {d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ : 0 < δ) (u : ℝ) (jf : qe hd δ u = 1) :
    ∃ (ℓ : qa d hd → ℂ) (C0 γ : ℝ), 1 ≤ C0 ∧ 0 < γ ∧ γ < 1 ∧ ℓ (fun _ _ => 1) = 1 ∧
      (∀ {f g}, pl f → pl g → ℓ (fun y v => f y v + g y v) = ℓ f + ℓ g) ∧
      (∀ (c : ℂ) {f}, pl f → ℓ (fun y v => c * f y v) = c * ℓ f) ∧
      (∀ {f}, pl f → ‖ℓ f‖ ≤ zc f) ∧
      (∀ {f}, pl f → ℓ (qj hd hδ u 0 f) = ℓ f) ∧
      (∀ {f}, pl f → (∀ y v, (f y v).im = 0) → (ℓ f).im = 0) ∧
      (∀ {f}, pl f → (∀ y v, (f y v).im = 0 ∧ 0 ≤ (f y v).re) → 0 ≤ (ℓ f).re) ∧
      (∀ {f}, pl f → ∀ n : ℕ,
        pf (fun y v => (qj hd hδ u 0)^[n] f y v - ℓ f) ≤ C0 * γ ^ n * pf f) := by
  let h := qz hd hδ u; let H := p4 hd δ u; have hH1 : 1 ≤ H := qo hd hδ u
  have jj : 0 < H := lt_of_lt_of_le zero_lt_one hH1; obtain ⟨_, jd, kg, jem, je3⟩ := p7 hd hδ u
  let κ := qn hd δ u; obtain ⟨hκ0, hκ1⟩ := w4 hd hδ u; let D0 := log (z9 hd δ u)
  have hD0 : 0 < D0 := log_pos (Pw hd hδ u); let γ := sqrt κ
  have hγ0 : 0 < γ := Real.sqrt_pos.mpr hκ0
  have hγ1 : γ < 1 := by rw [← sqrt_one]; exact sqrt_lt_sqrt (le_of_lt hκ0) hκ1
  have hγ_sq : γ ^ 2 = κ := sq_sqrt (le_of_lt hκ0)
  have Je : ∀ (r : q7 d hd) (n : ℕ) (y : qf) (v : z5 d hd y),
      (qj hd hδ u 0)^[n] (fun a b => (r a b : ℂ)) y v =
        (((h y v)⁻¹ * (pn hd δ u)^[n] (fun a b => h a b * r a b) y v : ℝ) : ℂ) := by
    intro r n; induction n with
    | zero =>
      intro y v; dsimp only [iterate_zero_apply]; rw [inv_mul_cancel_left₀ (ne_of_gt (jd.1 y v))]
    | succ n ih =>
      intro y v; rw [iterate_succ_apply', iterate_succ_apply']
      change ∑ x : {x : qf // x ≠ pk y},
          (py hd hδ u x.1 y x.2 v : ℂ) * Complex.exp (0 * (pg x.1 : ℂ)) *
            (qj hd hδ u 0)^[n] (fun a b => (r a b : ℂ)) x.1 (pq x.1 y x.2 v) =
        (((h y v)⁻¹ * ∑ x : {x : qf // x ≠ pk y}, exp (-δ * q4 hd x.1 y v - u * (pg x.1 : ℝ)) *
            (pn hd δ u)^[n] (fun a b => h a b * r a b)
              x.1 (pq x.1 y x.2 v) : ℝ) : ℂ)
      rw [ofReal_mul, ofReal_inv, Complex.ofReal_sum, mul_sum]; refine sum_congr rfl fun x _ => ?_
      rw [ofReal_mul, ih x.1 (pq x.1 y x.2 v), zero_mul, Complex.exp_zero, mul_one]
      have jbr : (qz hd hδ u x.1 (pq x.1 y x.2 v) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (jd.1 x.1 _))
      dsimp only [py, h]; rw [ofReal_mul, ofReal_mul, ofReal_inv, ofReal_mul, ofReal_inv]
      set A : ℂ := (qz hd hδ u x.1 (pq x.1 y x.2 v) : ℂ); set B : ℂ := (qz hd hδ u y v : ℂ)⁻¹
      set E : ℂ := (exp (-δ * q4 hd x.1 y v - u * (pg x.1 : ℝ)) : ℂ)
      set G : ℂ := ((pn hd δ u)^[n] (fun a b => qz hd hδ u a b * r a b) x.1 (pq x.1 y x.2 v) : ℂ)
      calc (B * E * A) * (A⁻¹ * G) = (A * A⁻¹) * (B * (E * G)) := by ring
        _ = B * (E * G) := by rw [mul_inv_cancel₀ jbr, one_mul]
  let L := pn hd δ u
  have jc0 : wk (4 * (d : ℝ) * δ) h := ⟨jd.1, (wz (show 3 * (d : ℝ) * δ ≤ 4 * (d : ℝ) * δ by
        have hdδ : 0 < (d : ℝ) * δ := by positivity
        linarith)
      (q6 jd)).2⟩
  have kn : ∀ n, L^[n] h = h := fun n => by
    rw [Pk hd hδ u n, jf, one_pow]; funext a b; exact one_mul _
  let jc := (2 + 24 * (d : ℝ) * δ * exp (4 * δ)) * H ^ 3 * (D0 + 1)
  have ji9 : 0 < jc := by positivity
  have jce : ∀ (q : q7 d hd) (Q : ℝ), 0 < Q → (∀ y v, q y v ≤ Q) →
      wk (4 * (d : ℝ) * δ) (fun y v => h y v * q y v) →
      ∃ c : ℝ, 0 ≤ c ∧ c ≤ Q ∧ ∀ m : ℕ, κ ^ m * D0 ≤ 1 →
        pf (fun y v => (qj hd hδ u 0)^[2 * (m + 1)] (fun a b => (q a b : ℂ)) y v -
          (c : ℂ)) ≤ 2 * jc * Q * κ ^ m := by
    intro q Q hQ hqQ hg; let g : q7 d hd := fun y v => h y v * q y v
    let js : ℕ → q7 d hd := fun m y v => (h y v)⁻¹ * L^[2 * (m + 1)] g y v
    have Kr : ∀ m y v, js m y v ≤ Q := fun m y v => by
      have hgh : ∀ a b, g a b ≤ Q * h a b := fun a b => by
        dsimp [g]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hqQ a b) (le_of_lt (jd.1 a b))
      have h1 := we hd δ u (2 * (m + 1)) hgh y v; rw [wr, kn] at h1
      calc (h y v)⁻¹ * L^[2 * (m + 1)] g y v ≤ (h y v)⁻¹ * (Q * h y v) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (le_of_lt (jd.1 y v)))
        _ = Q := by rw [mul_comm Q, inv_mul_cancel_left₀ (ne_of_gt (jd.1 y v))]
    have k3 : ∀ m : ℕ, κ ^ m * D0 ≤ 1 → let cm := L^[2 * (m + 1)] g pb (pr hd)
        0 < cm ∧ cm ≤ Q ∧
        (∀ y v, |js m y v - cm| ≤ jc * Q * κ ^ m) ∧
        pf (fun y v => ((js m y v - cm : ℝ) : ℂ)) ≤ jc * Q * κ ^ m := by
      intro m kh cm; have kk : 0 < cm := (qb hδ u hg (2 * (m + 1))).1 _ _
      have jb4 : cm ≤ Q := by
        have := Kr m pb (pr hd); dsimp only [js, h] at this; rwa [kg, inv_one, one_mul] at this
      obtain ⟨α, β, hα, hαβ, h1, h2, Kj⟩ := zp hd hδ u hg jc0 m
      rw [kn] at h1 h2; let gn : q7 d hd := fun y v => cm⁻¹ * L^[2 * (m + 1)] g y v
      have hgn1 : gn pb (pr hd) = 1 := inv_mul_cancel₀ (ne_of_gt kk)
      have h1' : wp (4 * (d : ℝ) * δ) (fun y v => (cm⁻¹ * α) * h y v) gn := by
        simpa [gn, mul_assoc] using Ph (inv_nonneg.mpr (le_of_lt kk)) h1
      have h2' : wp (4 * (d : ℝ) * δ) gn (fun y v => (cm⁻¹ * β) * h y v) := by
        simpa [gn, mul_assoc] using Ph (inv_nonneg.mpr (le_of_lt kk)) h2
      have Jn : (cm⁻¹ * β) / (cm⁻¹ * α) = β / α := by
        have : cm⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt kk); field_simp
      obtain ⟨jek, jja⟩ := Pd hd hδ hH1
        (mul_nonneg (pow_nonneg (le_of_lt hκ0) m) (le_of_lt hD0)) kh hgn1 kg jc0
        (fun a b => (qy hd hδ u a b).2) (by positivity)
        (mul_le_mul_of_nonneg_left hαβ (by positivity)) h1' h2' (by rwa [Jn])
      have K2 : ∀ y v, js m y v - cm = cm * (h y v)⁻¹ * (gn y v - h y v) := fun y v => by
        dsimp [js, gn]; have : cm ≠ 0 := ne_of_gt kk
        have : h y v ≠ 0 := ne_of_gt (jd.1 y v); field_simp
      have ks : ∀ y v, (h y v)⁻¹ ≤ H := fun y v => by
        simpa using inv_anti₀ (inv_pos.mpr jj) (qy hd hδ u y v).1
      have jli : H ^ 2 ≤ H ^ 3 := by nlinarith
      have jg4 : ∀ y v, |js m y v - cm| ≤ (2 * H ^ 3 * D0) * Q * κ ^ m := fun y v => by
        rw [K2, abs_mul, abs_mul, abs_of_pos kk, abs_of_pos (inv_pos.mpr (jd.1 y v))]
        calc cm * (h y v)⁻¹ * |gn y v - h y v|
            ≤ Q * H * (2 * H * (κ ^ m * D0)) := mul_le_mul (mul_le_mul jb4 (ks y v)
                (inv_nonneg.mpr (le_of_lt (jd.1 y v))) (le_of_lt hQ))
                (jek y v) (abs_nonneg _) (by positivity)
          _ = (2 * Q * D0 * κ ^ m) * H ^ 2 := by ring
          _ ≤ (2 * Q * D0 * κ ^ m) * H ^ 3 := mul_le_mul_of_nonneg_left jli (by positivity)
          _ = (2 * H ^ 3 * D0) * Q * κ ^ m := by ring
      have jfh : ∀ y v w, |(h y v)⁻¹ - (h y w)⁻¹| ≤
          (3 * (d : ℝ) * δ * exp (4 * δ) * H) * po v w := fun y v w => by
        have Jr : ∀ a b : z5 d hd y, (h y a)⁻¹ - (h y b)⁻¹ ≤
            (3 * (d : ℝ) * δ * exp (4 * δ) * H) * po a b := fun a b => by
          have h1 : (h y a)⁻¹ ≤ exp (3 * (d : ℝ) * δ * po a b) * (h y b)⁻¹ := by
            have hc := jd.2 y b a; rw [z4] at hc
            rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
              div_le_div_iff₀ (jd.1 y a) (jd.1 y b), one_mul]; linarith
          have h3r : 3 * (d : ℝ) * δ * po a b ≤ 4 * δ := by
            have := mul_le_mul_of_nonneg_left (za a b) (show 0 ≤ 3 * (d : ℝ) * δ by positivity)
            have heq : 3 * (d : ℝ) * δ * (1 / (d : ℝ)) = 3 * δ := by
              have hd0 : (d : ℝ) ≠ 0 := by positivity
              field_simp
            rw [heq] at this; linarith
          have jbx : exp (3 * (d : ℝ) * δ * po a b) - 1 ≤
              3 * (d : ℝ) * δ * exp (4 * δ) * po a b := by
            have ha1 : 1 - 3 * (d : ℝ) * δ * po a b ≤ exp (-(3 * (d : ℝ) * δ * po a b)) := by
              linarith [add_one_le_exp (-(3 * (d : ℝ) * δ * po a b))]
            have ha2 := mul_le_mul_of_nonneg_left ha1
              (le_of_lt (exp_pos (3 * (d : ℝ) * δ * po a b)))
            rw [mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero] at ha2
            have ha3 : exp (3 * (d : ℝ) * δ * po a b) * (3 * (d : ℝ) * δ * po a b) ≤
                exp (4 * δ) * (3 * (d : ℝ) * δ * po a b) :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h3r)
                (mul_nonneg (by positivity) (p6 a b))
            linarith [ha2, ha3, show exp (4 * δ) * (3 * (d : ℝ) * δ * po a b) =
              3 * (d : ℝ) * δ * exp (4 * δ) * po a b by ring]
          calc (h y a)⁻¹ - (h y b)⁻¹
              ≤ (exp (3 * (d : ℝ) * δ * po a b) - 1) * (h y b)⁻¹ := by linarith
            _ ≤ (3 * (d : ℝ) * δ * exp (4 * δ) * po a b) * H :=
                mul_le_mul jbx (ks y b) (inv_nonneg.mpr (le_of_lt (jd.1 y b)))
                  (mul_nonneg (by positivity) (p6 a b))
            _ = (3 * (d : ℝ) * δ * exp (4 * δ) * H) * po a b := by ring
        rw [abs_le]; exact ⟨by have := Jr w v; rw [z4] at this; linarith, Jr v w⟩
      have jjk : ∀ y v w, ‖((js m y v - cm : ℝ) : ℂ) - ((js m y w - cm : ℝ) : ℂ)‖ ≤
          (24 * (d : ℝ) * δ * exp (4 * δ) * H ^ 3 * D0 * Q * κ ^ m) * po v w := by
        intro y v w; rw [← ofReal_sub, norm_real, Real.norm_eq_abs, K2, K2]
        have hsp : cm * (h y v)⁻¹ * (gn y v - h y v) - cm * (h y w)⁻¹ * (gn y w - h y w) =
            cm * ((h y v)⁻¹ - (h y w)⁻¹) * (gn y v - h y v) +
            cm * (h y w)⁻¹ * ((gn y v - h y v) - (gn y w - h y w)) := by ring
        have ht1 : |cm * ((h y v)⁻¹ - (h y w)⁻¹) * (gn y v - h y v)| ≤
            (6 * (d : ℝ) * δ * exp (4 * δ) * H ^ 3 * D0 * Q * κ ^ m) * po v w := by
          rw [abs_mul, abs_mul, abs_of_pos kk]
          calc cm * |(h y v)⁻¹ - (h y w)⁻¹| * |gn y v - h y v|
              ≤ Q * ((3 * (d : ℝ) * δ * exp (4 * δ) * H) * po v w) * (2 * H * (κ ^ m * D0)) :=
                mul_le_mul (mul_le_mul jb4 (jfh y v w) (abs_nonneg _) (le_of_lt hQ))
                  (jek y v) (abs_nonneg _)
                  (mul_nonneg (le_of_lt hQ) (mul_nonneg (by positivity) (p6 v w)))
            _ = (6 * (d : ℝ) * δ * exp (4 * δ) * D0 * Q * κ ^ m * po v w) * H ^ 2 := by ring
            _ ≤ (6 * (d : ℝ) * δ * exp (4 * δ) * D0 * Q * κ ^ m * po v w) * H ^ 3 :=
                mul_le_mul_of_nonneg_left jli (mul_nonneg (by positivity) (p6 v w))
            _ = (6 * (d : ℝ) * δ * exp (4 * δ) * H ^ 3 * D0 * Q * κ ^ m) * po v w := by ring
        have ht2 : |cm * (h y w)⁻¹ * ((gn y v - h y v) - (gn y w - h y w))| ≤
            (16 * (d : ℝ) * δ * exp (4 * δ) * H ^ 3 * D0 * Q * κ ^ m) * po v w := by
          rw [abs_mul, abs_mul, abs_of_pos kk, abs_of_pos (inv_pos.mpr (jd.1 y w))]
          calc cm * (h y w)⁻¹ * |(gn y v - h y v) - (gn y w - h y w)|
              ≤ Q * H * ((16 * (d : ℝ) * δ * exp (4 * δ) * H * (κ ^ m * D0)) * po v w) :=
                mul_le_mul (mul_le_mul jb4 (ks y w)
                  (inv_nonneg.mpr (le_of_lt (jd.1 y w))) (le_of_lt hQ))
                  (jja y v w) (abs_nonneg _) (by positivity)
            _ = (16 * (d : ℝ) * δ * exp (4 * δ) * D0 * Q * κ ^ m * po v w) * H ^ 2 := by ring
            _ ≤ (16 * (d : ℝ) * δ * exp (4 * δ) * D0 * Q * κ ^ m * po v w) * H ^ 3 :=
                mul_le_mul_of_nonneg_left jli (mul_nonneg (by positivity) (p6 v w))
            _ = (16 * (d : ℝ) * δ * exp (4 * δ) * H ^ 3 * D0 * Q * κ ^ m) * po v w := by ring
        have jpd : 0 ≤ (d : ℝ) * δ * exp (4 * δ) * H ^ 3 * D0 * Q * κ ^ m *
            po v w := mul_nonneg (by positivity) (p6 v w)
        rw [hsp]; exact (abs_add_le _ _).trans (by linarith)
      have jao : (2 * H ^ 3 * D0) * Q * κ ^ m +
          24 * (d : ℝ) * δ * exp (4 * δ) * H ^ 3 * D0 * Q * κ ^ m ≤
          jc * Q * κ ^ m := by
        have h1 : D0 ≤ D0 + 1 := by linarith
        calc (2 * H ^ 3 * D0) * Q * κ ^ m + 24 * (d : ℝ) * δ * exp (4 * δ) * H ^ 3 * D0 * Q * κ ^ m
            = ((2 + 24 * (d : ℝ) * δ * exp (4 * δ)) * H ^ 3 * Q * κ ^ m) * D0 := by ring
          _ ≤ ((2 + 24 * (d : ℝ) * δ * exp (4 * δ)) * H ^ 3 * Q * κ ^ m) * (D0 + 1) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = jc * Q * κ ^ m := by dsimp [jc]; ring
      have jdo : 0 ≤ 24 * (d : ℝ) * δ * exp (4 * δ) * H ^ 3 * D0 * Q * κ ^ m := by positivity
      refine ⟨kk, jb4, fun y v => (jg4 y v).trans (by linarith), ?_⟩
      have hcs : zc (fun y v => ((js m y v - cm : ℝ) : ℂ)) ≤
          (2 * H ^ 3 * D0) * Q * κ ^ m := Px (by positivity) fun y v => by
        rw [norm_real, Real.norm_eq_abs]; exact jg4 y v
      have hcm' := Pl jdo jjk; unfold pf; linarith
    let jm : ℕ → ℝ := fun m => L^[2 * (m + 1)] g pb (pr hd)
    have Jp : ∀ m k : ℕ, κ ^ m * D0 ≤ 1 → |jm (m + k) - jm m| ≤ jc * Q * κ ^ m := fun m k hsm => by
      obtain ⟨_, _, jew, _⟩ := k3 m hsm
      let E := jc * Q * κ ^ m
      have hlo : ∀ y v, (jm m - E) * h y v ≤ L^[2 * (m + 1)] g y v := fun y v => by
        have h1 : jm m - E ≤ js m y v := by linarith [(abs_le.mp (jew y v)).1]
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (jd.1 y v)); dsimp only [js] at h2
        rwa [mul_comm (h y v)⁻¹, mul_assoc, inv_mul_cancel₀ (ne_of_gt (jd.1 y v)), mul_one] at h2
      have hhi : ∀ y v, L^[2 * (m + 1)] g y v ≤ (jm m + E) * h y v := fun y v => by
        have h1 : js m y v ≤ jm m + E := by linarith [(abs_le.mp (jew y v)).2]
        have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (jd.1 y v)); dsimp only [js] at h2
        rwa [mul_comm (h y v)⁻¹, mul_assoc, inv_mul_cancel₀ (ne_of_gt (jd.1 y v)), mul_one] at h2
      have jdb : L^[2 * k] (L^[2 * (m + 1)] g) = L^[2 * (m + k + 1)] g := by
        rw [← iterate_add_apply, show 2 * k + 2 * (m + 1) = 2 * (m + k + 1) by omega]
      have hlo' := we hd δ u (2 * k) hlo pb (pr hd); have hhi' := we hd δ u (2 * k) hhi pb (pr hd)
      rw [wr, kn, jdb] at hlo' hhi'; dsimp only [h] at hlo' hhi'; rw [kg, mul_one] at hlo' hhi'
      rw [abs_le]; exact ⟨by dsimp [jm]; linarith, by dsimp [jm]; linarith⟩
    have jmc : Tendsto (fun m : ℕ => κ ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hκ0) hκ1
    have jnz : CauchySeq jm := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp jmc)
        (min (1 / (D0 + 1)) (ε / (4 * jc * Q))) (by positivity)
      refine ⟨N, fun a ha b hb => ?_⟩
      have hκN : κ ^ N < min (1 / (D0 + 1)) (ε / (4 * jc * Q)) := by
        have hh := hN N (le_refl N); rwa [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hκ0 N)] at hh
      have jlo : κ ^ N * D0 ≤ 1 := by
        have h1 : κ ^ N ≤ 1 / (D0 + 1) := le_of_lt (lt_of_lt_of_le hκN (min_le_left _ _))
        calc κ ^ N * D0 ≤ (1 / (D0 + 1)) * (D0 + 1) :=
              mul_le_mul h1 (by linarith) (le_of_lt hD0) (by positivity)
          _ = 1 := one_div_mul_cancel (by positivity)
      obtain ⟨ka, rfl⟩ := Nat.exists_eq_add_of_le ha
      obtain ⟨kb, rfl⟩ := Nat.exists_eq_add_of_le hb
      have hda := Jp N ka jlo; have hdb := Jp N kb jlo
      have Ki : jc * Q * κ ^ N < ε / 4 := by
        have := mul_lt_mul_of_pos_left (lt_of_lt_of_le hκN (min_le_right _ _))
          (show 0 < jc * Q by positivity)
        have heq : jc * Q * (ε / (4 * jc * Q)) = ε / 4 := by field_simp
        rwa [heq] at this
      have jdj : |jm (N + ka) - jm (N + kb)| ≤ |jm (N + ka) - jm N| + |jm (N + kb) - jm N| := by
        simpa [abs_sub_comm (jm N)] using
          abs_add_le (jm (N + ka) - jm N) (jm N - jm (N + kb))
      rw [Real.dist_eq]; linarith
    let c := Classical.choose (cauchySeq_tendsto_of_complete jnz)
    have hct : Tendsto jm atTop (nhds c) :=
      Classical.choose_spec (cauchySeq_tendsto_of_complete jnz)
    have jof : 0 ≤ c := ge_of_tendsto hct (Filter.Eventually.of_forall fun m =>
      le_of_lt ((qb hδ u hg (2 * (m + 1))).1 _ _))
    have jm7 : c ≤ Q := le_of_tendsto hct (Filter.Eventually.of_forall fun m => by
      have := Kr m pb (pr hd)
      dsimp only [js, h] at this; rwa [kg, inv_one, one_mul] at this)
    refine ⟨c, jof, jm7, fun m hsm => ?_⟩
    have hcm_c : |c - jm m| ≤ jc * Q * κ ^ m :=
      le_of_tendsto ((hct.comp (Filter.tendsto_add_atTop_nat m)).sub_const (jm m)).abs
        (Filter.Eventually.of_forall fun k => by
          simpa only [Function.comp_def, add_comm k m] using Jp m k hsm)
    obtain ⟨_, _, _, jod⟩ := k3 m hsm
    have jki : pl (fun y v => ((js m y v - jm m : ℝ) : ℂ)) :=
      ⟨jc * Q * κ ^ m, jc * Q * κ ^ m, by positivity, by positivity,
        fun y v => by rw [norm_real, Real.norm_eq_abs]; exact (k3 m hsm).2.2.1 y v,
        fun y v w => by
          have hl0 : pl (fun y' v' => ((js m y' v' - jm m : ℝ) : ℂ)) := by
            have hgi := qb hδ u hg (2 * (m + 1))
            refine ⟨jc * Q * κ ^ m, 7 * (d : ℝ) * δ * exp (7 * δ) * Q,
              by positivity, by positivity, fun y' v' => by
                rw [norm_real, Real.norm_eq_abs]; exact (k3 m hsm).2.2.1 y' v',
              fun y' v' w' => ?_⟩
            have hqr : ∀ p1 p2 : z5 d hd y', js m y' p1 ≤
                exp (7 * (d : ℝ) * δ * po p1 p2) * js m y' p2 := fun p1 p2 => by
              have hi1 : (h y' p1)⁻¹ ≤ exp (3 * (d : ℝ) * δ * po p1 p2) * (h y' p2)⁻¹ := by
                have hc := jd.2 y' p2 p1; rw [z4] at hc
                rw [inv_eq_one_div, inv_eq_one_div, mul_one_div,
                  div_le_div_iff₀ (jd.1 y' p1) (jd.1 y' p2)]
                linarith
              exact (mul_le_mul hi1 (hgi.2 y' p1 p2) (le_of_lt (hgi.1 y' p1))
                (mul_nonneg (le_of_lt (exp_pos _))
                  (inv_nonneg.mpr (le_of_lt (jd.1 y' p2))))).trans (le_of_eq (by
                have he : exp (3 * (d : ℝ) * δ * po p1 p2) * exp (4 * (d : ℝ) * δ * po p1 p2) =
                    exp (7 * (d : ℝ) * δ * po p1 p2) := by
                  rw [← exp_add]; congr 1; ring
                dsimp [js]; rw [← he]; ring))
            have Jr : ∀ p1 p2 : z5 d hd y', js m y' p1 - js m y' p2 ≤
                (7 * (d : ℝ) * δ * exp (7 * δ) * Q) * po p1 p2 := fun p1 p2 => by
              have h7r : 7 * (d : ℝ) * δ * po p1 p2 ≤ 7 * δ := by
                have hh := mul_le_mul_of_nonneg_left (za p1 p2)
                  (show 0 ≤ 7 * (d : ℝ) * δ by positivity)
                have hd0 : (d : ℝ) ≠ 0 := by positivity
                exact hh.trans (le_of_eq (by field_simp))
              have he1 : exp (7 * (d : ℝ) * δ * po p1 p2) - 1 ≤
                  7 * (d : ℝ) * δ * exp (7 * δ) * po p1 p2 := by
                have a1 : 1 - 7 * (d : ℝ) * δ * po p1 p2 ≤ exp (-(7 * (d : ℝ) * δ * po p1 p2)) := by
                  linarith [add_one_le_exp (-(7 * (d : ℝ) * δ * po p1 p2))]
                have a2 := mul_le_mul_of_nonneg_left a1
                  (le_of_lt (exp_pos (7 * (d : ℝ) * δ * po p1 p2)))
                rw [mul_sub, mul_one, ← exp_add, add_neg_cancel, exp_zero] at a2
                linarith [mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h7r)
                  (mul_nonneg (show 0 ≤ 7 * (d : ℝ) * δ by positivity) (p6 p1 p2))]
              exact (show js m y' p1 - js m y' p2 ≤
                  (exp (7 * (d : ℝ) * δ * po p1 p2) - 1) * js m y' p2 by
                linarith [hqr p1 p2]).trans ((mul_le_mul he1 (Kr m y' p2)
                  (mul_nonneg (inv_nonneg.mpr (le_of_lt (jd.1 y' p2))) (le_of_lt (hgi.1 y' p2)))
                  (mul_nonneg (by positivity) (p6 p1 p2))).trans (le_of_eq (by ring)))
            rw [← ofReal_sub, norm_real, Real.norm_eq_abs,
              show (js m y' v' - jm m) - (js m y' w' - jm m) =
                js m y' v' - js m y' w' by ring, abs_le]
            exact ⟨by have := Jr w' v'; rw [z4] at this; linarith,
              by have := Jr v' w'; linarith⟩
          exact (wb hl0 y v w).trans (mul_le_mul_of_nonneg_right ((P8 _).trans jod) (p6 v w))⟩
    have jau : (fun y v => (qj hd hδ u 0)^[2 * (m + 1)] (fun a b => (q a b : ℂ)) y v -
        (c : ℂ)) = fun y v => ((js m y v - jm m : ℝ) : ℂ) - ((c - jm m : ℝ) : ℂ) := by
      funext y v; rw [Je]; change ((js m y v : ℝ) : ℂ) - (c : ℂ) = _; push_cast; ring
    rw [jau]
    calc pf (fun y v => ((js m y v - jm m : ℝ) : ℂ) - ((c - jm m : ℝ) : ℂ))
        ≤ pf (fun y v => ((js m y v - jm m : ℝ) : ℂ)) +
          pf (d := d) (hd := hd) (fun _ _ => ((c - jm m : ℝ) : ℂ)) :=
          (pm jki (pd _)).2
      _ ≤ jc * Q * κ ^ m + jc * Q * κ ^ m := by rw [wl, norm_real, Real.norm_eq_abs]; linarith
      _ = 2 * jc * Q * κ ^ m := by ring
  obtain ⟨jns, _, ja⟩ := Wa hd hδ u jf
  let Kop := 3 * (4 * Pu d hd δ u + 2)
  have jc1 : ∀ {f}, pl f → pf (qj hd hδ u 0 f) ≤ Kop * pf f := fun hf => (ja (by simp) hf).2.1
  let jg : ℝ := 2 + 1 / ((d : ℝ) * δ)
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, ∀ m : ℕ, M0 ≤ m → κ ^ m * D0 ≤ 1 := by
    have h0 : Tendsto (fun m : ℕ => κ ^ m * D0) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hκ0) hκ1).mul_const D0
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) 1 zero_lt_one
    exact ⟨N, fun m hm => le_of_lt (by
      have hh := hN m hm
      rwa [Real.dist_eq, sub_zero, abs_of_pos (mul_pos (pow_pos hκ0 m) hD0)] at hh)⟩
  let k5 : ℝ := max ((1 + Kop) * (2 * jc * (jg + 1) / (κ * γ)))
    ((2 + (Kop + 1) ^ (2 * (M0 + 1))) / γ ^ (2 * (M0 + 1)))
  have hk5_l : (1 + Kop) * (2 * jc * (jg + 1) / (κ * γ)) ≤ k5 := le_max_left _ _
  have hk5_r : (2 + (Kop + 1) ^ (2 * (M0 + 1))) / γ ^ (2 * (M0 + 1)) ≤ k5 := le_max_right _ _
  clear_value k5
  have ja7 : ∀ (r : q7 d hd), pl (fun y v => (r y v : ℂ)) → ∃ c : ℝ, ∀ n : ℕ,
        pf (fun y v => (qj hd hδ u 0)^[n] (fun a b => (r a b : ℂ)) y v - (c : ℂ)) ≤
          k5 * γ ^ n * pf (fun y v => (r y v : ℂ)) := by
    intro r hr; let N_r := pf (fun y v => (r y v : ℂ))
    by_cases hNr : N_r = 0
    · refine ⟨0, fun n => ?_⟩
      have hr0 : (fun y v => (r y v : ℂ)) = fun _ _ => 0 := by
        funext y v; apply norm_eq_zero.mp
        exact le_antisymm ((pz hr y v).trans ((qh _).trans hNr.le)) (norm_nonneg _)
      have jjx : ∀ k, (qj hd hδ u 0)^[k] (fun _ _ => (0 : ℂ)) = fun _ _ => 0 := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => rw [iterate_succ_apply', ih]; funext y v; simp [qj, p3]
      simp [hr0, jjx, wl]
    have kt : 0 < N_r := lt_of_le_of_ne (qd _) (Ne.symm hNr); let A := jg * N_r
    let q : q7 d hd := fun y v => r y v + A
    have Kp : ∀ y v, N_r ≤ q y v := fun y v => by
      have : |r y v| ≤ N_r := by
        have h1 := (pz hr y v).trans (qh _); rwa [norm_real, Real.norm_eq_abs] at h1
      have : 2 * N_r ≤ A := by
        dsimp [A, jg]; have : 0 ≤ (1 / ((d : ℝ) * δ)) * N_r := by positivity
        linarith
      dsimp [q]; linarith [neg_abs_le (r y v)]
    have jlw : ∀ y v, q y v ≤ (jg + 1) * N_r := fun y v => by
      have : |r y v| ≤ N_r := by
        have h1 := (pz hr y v).trans (qh _); rwa [norm_real, Real.norm_eq_abs] at h1
      dsimp [q, A]; linarith [le_abs_self (r y v)]
    have ji2 : wk (4 * (d : ℝ) * δ) (fun y v => h y v * q y v) := by
      refine ⟨fun y v => mul_pos (jd.1 y v) (lt_of_lt_of_le kt (Kp y v)), fun y v w => ?_⟩
      have hrl : r y v - r y w ≤ N_r * po v w := by
        have h1 := (wb hr y v w).trans (mul_le_mul_of_nonneg_right (P8 _) (p6 v w))
        rw [← ofReal_sub, norm_real, Real.norm_eq_abs] at h1; exact (le_abs_self _).trans h1
      have jhu : q y v ≤ exp ((d : ℝ) * δ * po v w) * q y w := by
        have h1 : (d : ℝ) * δ * po v w ≤ exp ((d : ℝ) * δ * po v w) - 1 := by
          linarith [add_one_le_exp ((d : ℝ) * δ * po v w)]
        have hqw : N_r / ((d : ℝ) * δ) ≤ q y w := by
          have h2 : 1 / ((d : ℝ) * δ) ≤ jg - 1 := by dsimp [jg]; linarith
          have h3 : (1 / ((d : ℝ) * δ)) * N_r ≤ (jg - 1) * N_r :=
            mul_le_mul_of_nonneg_right h2 (le_of_lt kt)
          have : |r y w| ≤ N_r := by
            have := (pz hr y w).trans (qh _); rwa [norm_real, Real.norm_eq_abs] at this
          have jdr : N_r / ((d : ℝ) * δ) = (1 / ((d : ℝ) * δ)) * N_r := by ring
          dsimp [q, A]; linarith [neg_abs_le (r y w)]
        have J5 : N_r * po v w ≤ (exp ((d : ℝ) * δ * po v w) - 1) * q y w := by
          calc N_r * po v w
              = ((d : ℝ) * δ * po v w) * (N_r / ((d : ℝ) * δ)) := by
                have hdδ0 : (d : ℝ) * δ ≠ 0 := by positivity
                field_simp
            _ ≤ (exp ((d : ℝ) * δ * po v w) - 1) * q y w := mul_le_mul h1 hqw (by positivity)
                  (le_trans (mul_nonneg (by positivity) (p6 v w)) h1)
        have : q y v - q y w = r y v - r y w := by dsimp [q]; ring
        linarith
      calc h y v * q y v
          ≤ (exp (3 * (d : ℝ) * δ * po v w) * h y w) * (exp ((d : ℝ) * δ * po v w) * q y w) :=
            mul_le_mul (jd.2 y v w) jhu (le_trans (le_of_lt kt) (Kp y v))
              (mul_nonneg (by positivity) (le_of_lt (jd.1 y w)))
        _ = exp (4 * (d : ℝ) * δ * po v w) * (h y w * q y w) := by
            have : exp (3 * (d : ℝ) * δ * po v w) * exp ((d : ℝ) * δ * po v w) =
                exp (4 * (d : ℝ) * δ * po v w) := by
              rw [← exp_add]; congr 1; ring
            rw [← this]; ring
    obtain ⟨cq, hcq0, jpe, jc2⟩ := jce q ((jg + 1) * N_r) (by positivity) jlw ji2
    refine ⟨cq - A, fun n => ?_⟩
    have ja4 : ∀ k (z : ℂ), (qj hd hδ u 0)^[k] (fun _ _ => z) = fun _ _ => z := by
      intro k z; induction k with
      | zero => rfl
      | succ k ih =>
        rw [iterate_succ_apply', ih]
        have heq : (fun _ : qf => fun _ => z) =
            fun y (v : z5 d hd y) => z * (1 : ℂ) := by funext _ _; simp
        rw [heq, (q0 hd hδ u 0).2.2, Qv hd hδ u jf]
    have jfc : ∀ k, (fun y v => (qj hd hδ u 0)^[k] (fun a b => (r a b : ℂ)) y v -
        ((cq - A : ℝ) : ℂ)) =
        fun y v => (qj hd hδ u 0)^[k] (fun a b => (q a b : ℂ)) y v - (cq : ℂ) := by
      intro k
      have jkj : ∀ j (f1 f2 : qa d hd), (qj hd hδ u 0)^[j] (fun a b => f1 a b + f2 a b) =
            fun a b => (qj hd hδ u 0)^[j] f1 a b + (qj hd hδ u 0)^[j] f2 a b := by
        intro j; induction j with
        | zero => intros; rfl
        | succ j ih =>
          intro f1 f2; simp only [Function.iterate_succ_apply, (q0 hd hδ u 0).1, ih]
      have hqc : (fun a b => (q a b : ℂ)) =
          fun a b => (r a b : ℂ) + (A : ℂ) := by funext a b; simp [q]
      funext y v; rw [hqc, jkj, ja4]; push_cast; ring
    have jiz : |cq - A| ≤ N_r := by
      have hq_ge : N_r ≤ cq := by
        by_contra hlt; push Not at hlt
        obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hκ0) hκ1))
          ((N_r - cq) / (4 * jc * (jg + 1) * N_r)) (by positivity)
        let m := max M0 N1; have hbd := jc2 m (hM0 m (le_max_left _ _))
        have jmj : N_r ≤ ((qj hd hδ u 0)^[2 * (m + 1)] (fun a b => (q a b : ℂ)) pb (pr hd)).re := by
          rw [Je]; dsimp only [h]; rw [ofReal_re, kg, inv_one, one_mul]
          have hgh : ∀ a b, N_r * h a b ≤ h a b * q a b := fun a b => by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Kp a b) (le_of_lt (jd.1 a b))
          have := we hd δ u (2 * (m + 1)) hgh pb (pr hd)
          rw [wr, kn] at this; dsimp only [h] at this; rwa [kg, mul_one] at this
        have Kw : pl (fun a b => (q a b : ℂ)) := by
          simpa only [q, ofReal_add] using (qr hr (pd (A : ℂ))).1
        have jby := (pm (pt hδ u jf Kw (2 * (m + 1))).1 (pd (cq : ℂ))).1
        have hpt := (abs_re_le_norm _).trans ((pz jby pb (pr hd)).trans ((qh _).trans hbd))
        simp only [Complex.sub_re, ofReal_re] at hpt
        have hκm : κ ^ m < (N_r - cq) / (4 * jc * (jg + 1) * N_r) := by
          have hh := hN1 m (le_max_right _ _)
          rwa [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hκ0 m)] at hh
        have kh : 2 * jc * ((jg + 1) * N_r) * κ ^ m < (N_r - cq) / 2 := by
          have := mul_lt_mul_of_pos_left hκm (show 0 < 2 * jc * ((jg + 1) * N_r) by positivity)
          have heq : 2 * jc * ((jg + 1) * N_r) *
              ((N_r - cq) / (4 * jc * (jg + 1) * N_r)) = (N_r - cq) / 2 := by
            have hd0 : 2 * jc * ((jg + 1) * N_r) ≠ 0 := by positivity
            have hdv : (N_r - cq) / (4 * jc * (jg + 1) * N_r) =
                ((N_r - cq) / 2) / (2 * jc * ((jg + 1) * N_r)) := by
              rw [div_div]; congr 1; ring
            rw [hdv, mul_div_cancel₀ _ hd0]
          rwa [heq] at this
        linarith [(abs_le.mp hpt).2]
      have : cq - A ≤ N_r := by dsimp [A]; linarith
      have : -N_r ≤ cq - A := by
        by_contra hlt; push Not at hlt
        have jm5 : ∀ y v, A - N_r ≤ q y v := fun y v => by
          have : |r y v| ≤ N_r := by
            have := (pz hr y v).trans (qh _); rwa [norm_real, Real.norm_eq_abs] at this
          dsimp [q]; linarith [neg_abs_le (r y v)]
        have jml : 0 < (A - N_r) - cq := by linarith
        obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp
          (tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hκ0) hκ1))
          (((A - N_r) - cq) / (4 * jc * (jg + 1) * N_r)) (by positivity)
        let m := max M0 N1; have hbd := jc2 m (hM0 m (le_max_left _ _))
        have jmj : A - N_r ≤ ((qj hd hδ u 0)^[2 * (m + 1)] (fun a b => (q a b : ℂ))
            pb (pr hd)).re := by
          rw [Je]; dsimp only [h]; rw [ofReal_re, kg, inv_one, one_mul]
          have hgh : ∀ a b, (A - N_r) * h a b ≤ h a b * q a b := fun a b => by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left (jm5 a b) (le_of_lt (jd.1 a b))
          have := we hd δ u (2 * (m + 1)) hgh pb (pr hd)
          rw [wr, kn] at this; dsimp only [h] at this; rwa [kg, mul_one] at this
        have Kw : pl (fun a b => (q a b : ℂ)) := by
          simpa only [q, ofReal_add] using (qr hr (pd (A : ℂ))).1
        have jby := (pm (pt hδ u jf Kw (2 * (m + 1))).1 (pd (cq : ℂ))).1
        have hpt := (abs_re_le_norm _).trans ((pz jby pb (pr hd)).trans ((qh _).trans hbd))
        simp only [Complex.sub_re, ofReal_re] at hpt
        have hκm : κ ^ m < ((A - N_r) - cq) / (4 * jc * (jg + 1) * N_r) := by
          have hh := hN1 m (le_max_right _ _)
          rwa [Real.dist_eq, sub_zero, abs_of_pos (pow_pos hκ0 m)] at hh
        have kh : 2 * jc * ((jg + 1) * N_r) * κ ^ m < ((A - N_r) - cq) / 2 := by
          have := mul_lt_mul_of_pos_left hκm (show 0 < 2 * jc * ((jg + 1) * N_r) by positivity)
          have heq : 2 * jc * ((jg + 1) * N_r) * (((A - N_r) - cq) / (4 * jc * (jg + 1) * N_r)) =
              ((A - N_r) - cq) / 2 := by
            have hd0 : 2 * jc * ((jg + 1) * N_r) ≠ 0 := by positivity
            have hdv : ((A - N_r) - cq) / (4 * jc * (jg + 1) * N_r) =
                (((A - N_r) - cq) / 2) / (2 * jc * ((jg + 1) * N_r)) := by
              rw [div_div]; congr 1; ring
            rw [hdv, mul_div_cancel₀ _ hd0]
          rwa [heq] at this
        linarith [(abs_le.mp hpt).2]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    by_cases jes : 2 * (M0 + 1) ≤ n
    · let m := n / 2 - 1
      have hmM : M0 ≤ m := by omega
      have jd7 := jc2 m (hM0 m hmM)
      have hκ_pow' : κ ^ m ≤ γ ^ n / (κ * γ) := by
        rw [le_div_iff₀ (mul_pos hκ0 hγ0)]
        calc κ ^ m * (κ * γ) = (γ ^ 2) ^ m * γ ^ 2 * γ := by rw [hγ_sq]; ring
          _ = γ ^ (2 * m + 3) := by rw [← pow_mul, ← pow_add, ← pow_succ]
          _ ≤ γ ^ n := pow_le_pow_of_le_one (le_of_lt hγ0) (le_of_lt hγ1) (by omega)
      have hC1 := hk5_l; rw [jfc n]
      rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
      · have hmj : 2 * (m + 1) = 2 * j := by omega
        rw [hmj] at jd7
        calc pf (fun y v => (qj hd hδ u 0)^[2 * j] (fun a b => (q a b : ℂ)) y v - (cq : ℂ))
            ≤ 2 * jc * ((jg + 1) * N_r) * (γ ^ (2 * j) / (κ * γ)) :=
              jd7.trans (mul_le_mul_of_nonneg_left hκ_pow' (by positivity))
          _ ≤ (1 + Kop) * (2 * jc * (jg + 1) / (κ * γ)) * γ ^ (2 * j) * N_r := by
              have : 0 ≤ Kop * (2 * jc * (jg + 1) / (κ * γ) * γ ^ (2 * j) * N_r) := by positivity
              have heq : 2 * jc * ((jg + 1) * N_r) * (γ ^ (2 * j) / (κ * γ)) =
                  1 * (2 * jc * (jg + 1) / (κ * γ)) * γ ^ (2 * j) * N_r := by ring
              rw [heq]; linarith
          _ ≤ k5 * γ ^ (2 * j) * N_r := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC1 (by positivity)) (le_of_lt kt)
      · have hmj : 2 * (m + 1) = 2 * j := by omega
        rw [hmj] at jd7
        have jdl : (fun y v => (qj hd hδ u 0)^[2 * j + 1] (fun a b => (q a b : ℂ)) y v - (cq : ℂ)) =
            qj hd hδ u 0 (fun y v =>
              (qj hd hδ u 0)^[2 * j] (fun a b => (q a b : ℂ)) y v - (cq : ℂ)) := by
          rw [iterate_succ_apply', (q0 hd hδ u 0).2.1]
          have hc1 : qj hd hδ u 0 (fun _ _ => (cq : ℂ)) = fun _ _ => (cq : ℂ) := ja4 1 (cq : ℂ)
          rw [hc1]
        have Kw : pl (fun a b => (q a b : ℂ)) := by
          simpa only [q, ofReal_add] using (qr hr (pd (A : ℂ))).1
        have jby := (pm (pt hδ u jf Kw (2 * j)).1 (pd (cq : ℂ))).1; rw [jdl]
        calc pf (qj hd hδ u 0 _)
            ≤ Kop * (2 * jc * ((jg + 1) * N_r) * (γ ^ (2 * j + 1) / (κ * γ))) :=
              (jc1 jby).trans (mul_le_mul_of_nonneg_left
                (jd7.trans (mul_le_mul_of_nonneg_left hκ_pow' (by positivity))) (le_of_lt jns))
          _ ≤ (1 + Kop) * (2 * jc * (jg + 1) / (κ * γ)) * γ ^ (2 * j + 1) * N_r := by
              have : 0 ≤ (2 * jc * (jg + 1) / (κ * γ)) * γ ^ (2 * j + 1) * N_r := by positivity
              have heq : Kop * (2 * jc * ((jg + 1) * N_r) * (γ ^ (2 * j + 1) / (κ * γ))) =
                  Kop * (2 * jc * (jg + 1) / (κ * γ)) * γ ^ (2 * j + 1) * N_r := by ring
              rw [heq]; linarith
          _ ≤ k5 * γ ^ (2 * j + 1) * N_r := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hC1 (by positivity)) (le_of_lt kt)
    · push Not at jes
      have jfv : ∀ k, pf ((qj hd hδ u 0)^[k] (fun a b => (r a b : ℂ))) ≤ (Kop + 1) ^ k * N_r := by
        intro k; induction k with
        | zero => simp [N_r]
        | succ k ih =>
          rw [iterate_succ_apply']
          calc pf (qj hd hδ u 0 _)
              ≤ Kop * ((Kop + 1) ^ k * N_r) := (jc1 (pt hδ u jf hr k).1).trans
                  (mul_le_mul_of_nonneg_left ih (le_of_lt jns))
            _ ≤ (Kop + 1) ^ (k + 1) * N_r := by
                rw [pow_succ']
                exact (mul_assoc _ _ _).symm.le.trans
                  (mul_le_mul_of_nonneg_right (show Kop * (Kop + 1) ^ k ≤ (Kop + 1) * (Kop + 1) ^ k
                    from mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                    (le_of_lt kt))
      have J1 : (Kop + 1) ^ n ≤ (Kop + 1) ^ (2 * (M0 + 1)) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hγ_ge : γ ^ (2 * (M0 + 1)) ≤ γ ^ n :=
        pow_le_pow_of_le_one (le_of_lt hγ0) (le_of_lt hγ1) (by omega)
      have hC2 := hk5_r
      calc pf (fun y v => (qj hd hδ u 0)^[n] (fun a b => (r a b : ℂ)) y v - ((cq - A : ℝ) : ℂ))
          ≤ (Kop + 1) ^ n * N_r + N_r := by
            refine (pm (pt hδ u jf hr n).1 (pd _)).2.trans ?_
            rw [wl, norm_real, Real.norm_eq_abs]; exact add_le_add (jfv n) jiz
        _ ≤ (2 + (Kop + 1) ^ (2 * (M0 + 1))) * N_r := by
            have := mul_le_mul_of_nonneg_right J1 (le_of_lt kt); linarith
        _ = ((2 + (Kop + 1) ^ (2 * (M0 + 1))) / γ ^ (2 * (M0 + 1))) * γ ^ (2 * (M0 + 1)) * N_r := by
            rw [div_mul_cancel₀ _ (by positivity)]
        _ ≤ k5 * γ ^ n * N_r := mul_le_mul_of_nonneg_right
              (mul_le_mul hC2 hγ_ge (by positivity) (le_trans (by positivity) hC2))
              (le_of_lt kt)
  have jax : ∀ {f : qa d hd}, pl f → pl (fun y v => ((f y v).re : ℂ)) ∧
      pf (fun y v => ((f y v).re : ℂ)) ≤ pf f := fun {f} hf => by
    have hs : ∀ y v, ‖((f y v).re : ℂ)‖ ≤ zc f := fun y v => by
      rw [norm_real, Real.norm_eq_abs]; exact (abs_re_le_norm _).trans (pz hf y v)
    have hm : ∀ y v w, ‖((f y v).re : ℂ) - ((f y w).re : ℂ)‖ ≤ wj f * po v w := fun y v w => by
        rw [← ofReal_sub, norm_real, Real.norm_eq_abs, ← Complex.sub_re]
        exact (abs_re_le_norm _).trans (wb hf y v w)
    exact ⟨⟨_, _, q1 f, qi f, hs, hm⟩, add_le_add (Px (q1 f) hs) (Pl (qi f) hm)⟩
  have jb1 : ∀ {f : qa d hd}, pl f → pl (fun y v => ((f y v).im : ℂ)) ∧
      pf (fun y v => ((f y v).im : ℂ)) ≤ pf f := fun {f} hf => by
    have hs : ∀ y v, ‖((f y v).im : ℂ)‖ ≤ zc f := fun y v => by
      rw [norm_real, Real.norm_eq_abs]; exact (abs_im_le_norm _).trans (pz hf y v)
    have hm : ∀ y v w, ‖((f y v).im : ℂ) - ((f y w).im : ℂ)‖ ≤ wj f * po v w := fun y v w => by
        rw [← ofReal_sub, norm_real, Real.norm_eq_abs, ← Complex.sub_im]
        exact (abs_im_le_norm _).trans (wb hf y v w)
    exact ⟨⟨_, _, q1 f, qi f, hs, hm⟩, add_le_add (Px (q1 f) hs) (Pl (qi f) hm)⟩
  let C0 := max 1 (2 * k5); have jjb : 1 ≤ C0 := le_max_left _ _
  have jbv : ∀ f : qa d hd, pl f → ∃ c : ℂ, ∀ n : ℕ,
        pf (fun y v => (qj hd hδ u 0)^[n] f y v - c) ≤ C0 * γ ^ n * pf f := by
    intro f hf; obtain ⟨cr, hcr⟩ := ja7 (fun y v => (f y v).re) (jax hf).1
    obtain ⟨ci, hci⟩ := ja7 (fun y v => (f y v).im) (jb1 hf).1
    refine ⟨(cr : ℂ) + I * (ci : ℂ), fun n => ?_⟩
    have hlin : ∀ k (g₁ g₂ : qa d hd), (qj hd hδ u 0)^[k] (fun y v => g₁ y v + I * g₂ y v) =
          fun y v => (qj hd hδ u 0)^[k] g₁ y v + I * (qj hd hδ u 0)^[k] g₂ y v := by
      intro k; induction k with
      | zero => intros; rfl
      | succ k ih =>
        intro g₁ g₂
        simp only [Function.iterate_succ_apply, (q0 hd hδ u 0).1, (q0 hd hδ u 0).2.2, ih]
    have jg0 : f = fun y v => ((f y v).re : ℂ) + I * ((f y v).im : ℂ) := by
      funext y v; simp [mul_comm I]
    have jhn : (fun y v => (qj hd hδ u 0)^[n] f y v - ((cr : ℂ) + I * (ci : ℂ))) =
        fun y v => ((qj hd hδ u 0)^[n] (fun a b => ((f a b).re : ℂ)) y v - (cr : ℂ)) +
          I * ((qj hd hδ u 0)^[n] (fun a b => ((f a b).im : ℂ)) y v - (ci : ℂ)) := by
      conv_lhs => rw [jg0, hlin]
      funext y v; ring
    have hl1 := (pm (pt hδ u jf (jax hf).1 n).1 (pd (cr : ℂ))).1
    have hl2 := (pm (pt hδ u jf (jb1 hf).1 n).1 (pd (ci : ℂ))).1
    have jid : 0 ≤ k5 := le_trans (by positivity) hk5_l
    rw [jhn]
    calc pf _ ≤ pf (fun y v => (qj hd hδ u 0)^[n] (fun a b => ((f a b).re : ℂ)) y v - (cr : ℂ)) +
          ‖I‖ * pf (fun y v => (qj hd hδ u 0)^[n] (fun a b => ((f a b).im : ℂ)) y v - (ci : ℂ)) :=
          (qr hl1 (pp I hl2).1).2.trans (add_le_add le_rfl (pp I hl2).2)
      _ ≤ 2 * k5 * γ ^ n * pf f := by
          rw [norm_I, one_mul]
          have b1 := (hcr n).trans (mul_le_mul_of_nonneg_left (jax hf).2 (by positivity))
          have b2 := (hci n).trans (mul_le_mul_of_nonneg_left (jb1 hf).2 (by positivity))
          linarith
      _ ≤ C0 * γ ^ n * pf f := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (qd f)
  classical
  let ℓ : qa d hd → ℂ := fun f => if hf : pl f then Classical.choose (jbv f hf) else 0
  have hℓ_gap : ∀ {f}, pl f → ∀ n : ℕ,
      pf (fun y v => (qj hd hδ u 0)^[n] f y v - ℓ f) ≤ C0 * γ ^ n * pf f := by
    intro f hf; simpa [ℓ, dif_pos hf] using Classical.choose_spec (jbv f hf)
  have hℓ_tend : ∀ {f}, pl f → Tendsto (fun n => (qj hd hδ u 0)^[n] f pb (pr hd))
        atTop (nhds (ℓ f)) := fun {f} hf => by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ0) hγ1).const_mul
        C0).mul_const (pf f))
    have hdl := (pm (pt hδ u jf hf n).1 (pd (ℓ f))).1
    exact (pz hdl _ _).trans ((qh _).trans (hℓ_gap hf n))
  have hℓ_one : ℓ (fun _ _ => 1) = 1 := by
    have jlc : ∀ n, (qj hd hδ u 0)^[n] (fun _ _ => (1 : ℂ)) = fun _ _ => 1 := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', ih, Qv hd hδ u jf]
    exact tendsto_nhds_unique (hℓ_tend (pd 1)) (by simp only [jlc]; exact tendsto_const_nhds)
  have hℓ_add : ∀ {f g}, pl f → pl g →
      ℓ (fun y v => f y v + g y v) = ℓ f + ℓ g := fun {f g} hf hg => by
    have hit : ∀ n, (qj hd hδ u 0)^[n] (fun y v => f y v + g y v) =
        fun y v => (qj hd hδ u 0)^[n] f y v + (qj hd hδ u 0)^[n] g y v := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', iterate_succ_apply',
          iterate_succ_apply', ih, (q0 hd hδ u 0).1]
    refine tendsto_nhds_unique (hℓ_tend (qr hf hg).1) ?_
    simpa only [hit] using (hℓ_tend hf).add (hℓ_tend hg)
  have hℓ_smul : ∀ (c : ℂ) {f}, pl f → ℓ (fun y v => c * f y v) = c * ℓ f := fun c {f} hf => by
    have hit : ∀ n, (qj hd hδ u 0)^[n] (fun y v => c * f y v) =
        fun y v => c * (qj hd hδ u 0)^[n] f y v := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, (q0 hd hδ u 0).2.2]
    refine tendsto_nhds_unique (hℓ_tend (pp c hf).1) ?_
    simpa only [hit] using (hℓ_tend hf).const_mul c
  have hℓ_sup : ∀ {f}, pl f → ‖ℓ f‖ ≤ zc f := fun {f} hf =>
    le_of_tendsto (hℓ_tend hf).norm (Filter.Eventually.of_forall fun n =>
      (pz (pt hδ u jf hf n).1 _ _).trans (pt hδ u jf hf n).2)
  have hℓ_inv : ∀ {f}, pl f → ℓ (qj hd hδ u 0 f) = ℓ f := fun {f} hf => by
    have h1 := (hℓ_tend hf).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 := hℓ_tend (pt hδ u jf hf 1).1
    exact tendsto_nhds_unique h2 (h1.congr fun n => by
      change (qj hd hδ u 0)^[n + 1] f pb (pr hd) = (qj hd hδ u 0)^[n] (qj hd hδ u 0 f) pb (pr hd)
      rw [Function.iterate_succ_apply])
  have hℓ_real : ∀ {f}, pl f → (∀ y v, (f y v).im = 0) → (ℓ f).im = 0 := fun {f} hf hfim => by
      have jam : f = fun y v => ((f y v).re : ℂ) := by
        funext y v; apply Complex.ext <;> simp [hfim y v]
      have ht := (Complex.continuous_im.continuousAt.tendsto).comp (hℓ_tend hf)
      refine tendsto_nhds_unique ht ?_
      have h0 : ∀ n, ((qj hd hδ u 0)^[n] f pb (pr hd)).im = 0 := fun n => by
        conv_lhs => rw [jam]
        rw [Je]; simp
      simp only [Function.comp_def, h0]; exact tendsto_const_nhds
  have hℓ_pos : ∀ {f}, pl f → (∀ y v, (f y v).im = 0 ∧ 0 ≤ (f y v).re) →
      0 ≤ (ℓ f).re := fun {f} hf hfp => by
    have jam : f = fun y v => ((f y v).re : ℂ) := by
      funext y v; apply Complex.ext <;> simp [(hfp y v).1]
    have jo7 := (Complex.continuous_re.continuousAt.tendsto).comp (hℓ_tend hf)
    refine ge_of_tendsto jo7 (Filter.Eventually.of_forall fun n => ?_)
    simp only [Function.comp_def]
    conv_rhs => rw [jam]
    rw [Je]; dsimp only [h]; rw [ofReal_re, kg, inv_one, one_mul]
    have h0 : ∀ a b, (0 : ℝ) ≤ h a b * (f a b).re :=
      fun a b => mul_nonneg (le_of_lt (jd.1 a b)) (hfp a b).2
    have h1 := we hd δ u n h0 pb (pr hd)
    have hz0 : ∀ k, (pn hd δ u)^[k] (fun _ _ => (0 : ℝ)) = fun _ _ => 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [iterate_succ_apply', ih]; funext a b; unfold pn; simp
    rwa [hz0] at h1
  exact ⟨ℓ, C0, γ, jjb, hγ0, hγ1, hℓ_one, hℓ_add, hℓ_smul, hℓ_sup, hℓ_inv, hℓ_real, hℓ_pos, hℓ_gap⟩

private theorem Wt0 {d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ : 0 < δ) (u : ℝ)
    (jf : qe hd δ u = 1) (jaw : ∀ u' : ℝ, 1 ≤ qe hd δ u') :
    ∃ (ℓ : qa d hd → ℂ) (C0 γ r₀ σ2 C_w C3 : ℝ),
      1 ≤ C0 ∧ 0 < γ ∧ γ < 1 ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ 0 < σ2 ∧ 0 < C_w ∧ 0 < C3 ∧
      ℓ (fun _ _ => 1) = 1 ∧
      (∀ {f g}, pl f → pl g → ℓ (fun y v => f y v + g y v) = ℓ f + ℓ g) ∧
      (∀ (c : ℂ) {f}, pl f → ℓ (fun y v => c * f y v) = c * ℓ f) ∧
      (∀ {f g}, pl f → pl g → ℓ (fun y v => f y v - g y v) = ℓ f - ℓ g) ∧
      (∀ {f}, pl f → ‖ℓ f‖ ≤ pf f) ∧ (∀ {f}, pl f → ℓ (qj hd hδ u 0 f) = ℓ f) ∧
      (∀ {f}, pl f → ∀ n : ℕ,
        pf (fun y v => (qj hd hδ u 0)^[n] f y v - ℓ f) ≤ C0 * γ ^ n * pf f) ∧
      (∀ z : ℂ, ‖z‖ ≤ r₀ → ∃ (w : qa d hd) (ev : ℂ),
        pl w ∧ ℓ w = 0 ∧ pf w ≤ C_w * ‖z‖ ∧ pf w ≤ 1 / 2 ∧
        qj hd hδ u z (fun y v => 1 + w y v) = (fun y v => ev * (1 + w y v)) ∧
        ‖ev - (1 + (σ2 : ℂ) * z ^ 2)‖ ≤ C3 * ‖z‖ ^ 3) := by
  obtain ⟨ℓ, C0, γ, hC0, hγ0, hγ1, hℓ1, hℓ_add, hℓ_smul, hℓ_sup, hℓ_inv, hℓ_real, hℓ_pos,
    hℓ_gap⟩ := Zh hd hδ u jf
  obtain ⟨hK, jv, ja⟩ := Wa hd hδ u jf
  let K := 3 * (4 * Pu d hd δ u + 2)
  have hℓ_sub : ∀ {f g}, pl f → pl g →
      ℓ (fun y v => f y v - g y v) = ℓ f - ℓ g := fun {f g} hf hg => by
    have heq : (fun y v => f y v - g y v) = fun y v => f y v + (-1 : ℂ) * g y v := by
      funext y v; ring
    rw [heq, hℓ_add hf (pp (-1) hg).1, hℓ_smul (-1) hg]; ring
  have hℓ_norm : ∀ {f}, pl f → ‖ℓ f‖ ≤ pf f := fun hf => (hℓ_sup hf).trans (qh _)
  have hℓ_const : ∀ c : ℂ, ℓ (fun _ _ => c) = c := fun c => by
    simpa [hℓ1] using hℓ_smul c (pd (1 : ℂ))
  let Q0 : qa d hd → qa d hd := fun f y v => f y v - ℓ f
  have hQ0 : ∀ {f}, pl f → pl (Q0 f) ∧ ℓ (Q0 f) = 0 ∧ pf (Q0 f) ≤ 2 * pf f :=
    fun {f} hf => ⟨(pm hf (pd _)).1, by rw [hℓ_sub hf (pd _), hℓ_const, sub_self],
      (pm hf (pd _)).2.trans (by rw [wl]; linarith [hℓ_norm hf])⟩
  let j6 := C0 / (1 - γ); have Ji : 0 < j6 := div_pos (by linarith) (by linarith)
  have hCres : 1 ≤ j6 := by
    have : 1 - γ ≤ C0 := by linarith
    exact (one_le_div (by linarith)).mpr this
  have jk3 : ∃ R0 : qa d hd → qa d hd, (∀ {r}, pl r → ℓ r = 0 →
        pl (R0 r) ∧ ℓ (R0 r) = 0 ∧ pf (R0 r) ≤ j6 * pf r ∧
        (∀ y v, R0 r y v - qj hd hδ u 0 (R0 r) y v = r y v) ∧
        ((∀ y v, (r y v).im = 0) → ∀ y v, (R0 r y v).im = 0)) ∧
      (∀ {r}, pl r → ℓ r = 0 → R0 (fun y v => r y v - qj hd hδ u 0 r y v) = r) ∧
      (∀ {a₁ a₂}, pl a₁ → ℓ a₁ = 0 → pl a₂ → ℓ a₂ = 0 →
        (fun y v => R0 a₁ y v - R0 a₂ y v) = R0 (fun y v => a₁ y v - a₂ y v)) := by
    let R0 : qa d hd → qa d hd := fun r y v => ∑' n : ℕ, (qj hd hδ u 0)^[n] r y v
    have hR0 : ∀ {r}, pl r → ℓ r = 0 → pl (R0 r) ∧ ℓ (R0 r) = 0 ∧ pf (R0 r) ≤ j6 * pf r ∧
        (∀ y v, R0 r y v - qj hd hδ u 0 (R0 r) y v = r y v) ∧
        ((∀ y v, (r y v).im = 0) → ∀ y v, (R0 r y v).im = 0) := by
      intro r hr hℓr
      have jik : ∀ n, pf ((qj hd hδ u 0)^[n] r) ≤ C0 * pf r * γ ^ n := fun n => by
        have := hℓ_gap hr n; rw [hℓr] at this; simpa [sub_zero, mul_right_comm] using this
      have jt : Summable fun n => pf ((qj hd hδ u 0)^[n] r) :=
        Summable.of_nonneg_of_le (fun _ => qd _) jik
          ((summable_geometric_of_lt_one (le_of_lt hγ0) hγ1).mul_left _)
      have K9 : ∀ n, pl ((qj hd hδ u 0)^[n] r) := fun n => (pt hδ u jf hr n).1
      obtain ⟨hpt, jia, jjn⟩ := Q9 K9 jt
      have hbdR : pf (R0 r) ≤ j6 * pf r := jjn.trans ((jt.tsum_le_tsum jik
          ((summable_geometric_of_lt_one (le_of_lt hγ0) hγ1).mul_left _)).trans
          (le_of_eq (by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (le_of_lt hγ0) hγ1]
            dsimp [j6]; ring)))
      have jhb : ∀ y v, R0 r y v - qj hd hδ u 0 (R0 r) y v = r y v := fun y v => by
        have jha : qj hd hδ u 0 (R0 r) y v = ∑' n, (qj hd hδ u 0)^[n + 1] r y v := by
          have h0 : qj hd hδ u 0 (R0 r) y v = ∑ x : {x : qf // x ≠ pk y},
              (py hd hδ u x.1 y x.2 v : ℂ) * ∑' n, (qj hd hδ u 0)^[n] r x.1 (pq x.1 y x.2 v) := by
            change ∑ x : {x : qf // x ≠ pk y},
              (py hd hδ u x.1 y x.2 v : ℂ) * Complex.exp (0 * (pg x.1 : ℂ)) *
                R0 r x.1 (pq x.1 y x.2 v) = _
            refine sum_congr rfl fun x _ => ?_
            rw [zero_mul, Complex.exp_zero, mul_one]
          rw [h0]; simp_rw [← Summable.tsum_mul_left _ (hpt _ _)]
          rw [← Summable.tsum_finsetSum fun x _ => (hpt _ _).mul_left _]
          refine tsum_congr fun n => ?_
          rw [iterate_succ_apply']
          change _ = ∑ x : {x : qf // x ≠ pk y},
            (py hd hδ u x.1 y x.2 v : ℂ) * Complex.exp (0 * (pg x.1 : ℂ)) *
              (qj hd hδ u 0)^[n] r x.1 (pq x.1 y x.2 v)
          exact sum_congr rfl fun x _ => by rw [zero_mul, Complex.exp_zero, mul_one]
        have hsp := (hpt y v).sum_add_tsum_nat_add 1
        simp only [sum_range_one, iterate_zero_apply] at hsp
        change (∑' n, (qj hd hδ u 0)^[n] r y v) - _ = _; rw [jha, ← hsp]; ring
      have hℓR : ℓ (R0 r) = 0 := by
        have jb8 : ∀ N, pl (fun y v => ∑ n ∈ range N, (qj hd hδ u 0)^[n] r y v) ∧
            ℓ (fun y v => ∑ n ∈ range N, (qj hd hδ u 0)^[n] r y v) = 0 := by
          intro N; induction N with
          | zero => exact ⟨pd 0, hℓ_const 0⟩
          | succ N ih =>
            simp_rw [sum_range_succ]
            have hℓn : ∀ k, ℓ ((qj hd hδ u 0)^[k] r) = 0 := by
              intro k; induction k with
              | zero => exact hℓr
              | succ k ik => rw [iterate_succ_apply', hℓ_inv (K9 k), ik]
            exact ⟨(qr ih.1 (K9 N)).1, by rw [hℓ_add ih.1 (K9 N), ih.2, hℓn N, add_zero]⟩
        apply norm_eq_zero.mp; apply le_antisymm _ (norm_nonneg _); by_contra hgt; push Not at hgt
        have jlg : Tendsto (fun N => ∑' k, pf ((qj hd hδ u 0)^[k + N] r))
            atTop (nhds 0) := by
          have ht := tendsto_iff_norm_sub_tendsto_zero.mp jt.hasSum.tendsto_sum_nat
          refine ht.congr fun N => ?_
          have hsp := jt.sum_add_tsum_nat_add N
          rw [Real.norm_eq_abs, show (∑ i ∈ range N, pf ((qj hd hδ u 0)^[i] r)) -
            ∑' n, pf ((qj hd hδ u 0)^[n] r) =
            -(∑' k, pf ((qj hd hδ u 0)^[k + N] r)) by linarith,
            abs_neg, abs_of_nonneg (tsum_nonneg fun _ => qd _)]
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp jlg) (‖ℓ (R0 r)‖ / 2) (by positivity)
        have hltN : ∑' k, pf ((qj hd hδ u 0)^[k + N] r) < ‖ℓ (R0 r)‖ / 2 := by
          have hh := hN N (le_refl N)
          rwa [Real.dist_eq, sub_zero,
          abs_of_nonneg (tsum_nonneg fun _ => qd _)] at hh
        have jdd : (fun y v => R0 r y v - ∑ n ∈ range N, (qj hd hδ u 0)^[n] r y v) =
            fun y v => ∑' k, (qj hd hδ u 0)^[k + N] r y v := by
          funext y v; have hsp := (hpt y v).sum_add_tsum_nat_add N
          dsimp [R0]; rw [← hsp]; ring
        obtain ⟨_, jne, jlf⟩ := Q9 (fun k => K9 (k + N)) (jt.comp_injective (add_left_injective N))
        have hℓ_eq : ℓ (R0 r) = ℓ (fun y v => ∑' k, (qj hd hδ u 0)^[k + N] r y v) := by
          rw [← jdd, hℓ_sub jia (jb8 N).1, (jb8 N).2, sub_zero]
        have hle := hℓ_eq ▸ (hℓ_norm jne).trans jlf; linarith
      have jcr : (∀ y v, (r y v).im = 0) → ∀ y v, (R0 r y v).im = 0 := fun hrim y v => by
        have jnm : ∀ n a b, ((qj hd hδ u 0)^[n] r a b).im = 0 := by
          intro n; induction n with
          | zero => exact hrim
          | succ n ih =>
            intro a b; rw [iterate_succ_apply']
            have jj5 : ∀ (g : qa d hd), (qj hd hδ u 0 g a b).im = ∑ x : {x : qf // x ≠ pk a},
                  py hd hδ u x.1 a x.2 b * (g x.1 (pq x.1 a x.2 b)).im :=
              fun g => by unfold qj p3; simp [im_sum, Complex.mul_im]
            rw [jj5]; exact sum_eq_zero fun x _ => by rw [ih x.1 _, mul_zero]
        have := Complex.imCLM.map_tsum (hpt y v); simpa [R0, jnm] using this
      exact ⟨jia, hℓR, hbdR, jhb, jcr⟩
    have J2 : ∀ {r}, pl r → ℓ r = 0 →
        R0 (fun y v => r y v - qj hd hδ u 0 r y v) = r := fun {r} hr hℓr => by
      let s : qa d hd := fun y v => r y v - qj hd hδ u 0 r y v
      have hs : pl s := (pm hr (pt hδ u jf hr 1).1).1
      have hℓs : ℓ s = 0 := by
        have hm1 : pl (qj hd hδ u 0 r) := (pt hδ u jf hr 1).1
        rw [hℓ_sub hr hm1, hℓ_inv hr, sub_self]
      obtain ⟨hlR, hℓR, _, kw, _⟩ := hR0 hs hℓs
      let Kz : qa d hd := fun y v => R0 s y v - r y v
      have hdl : pl Kz := (pm hlR hr).1
      have hℓd : ℓ Kz = 0 := by rw [hℓ_sub hlR hr, hℓR, hℓr, sub_self]
      have hfix : ∀ n, (qj hd hδ u 0)^[n] Kz = Kz := by
        have h1 : qj hd hδ u 0 Kz = Kz := by
          funext y v; rw [(q0 hd hδ u 0).2.1]
          have := kw y v; dsimp [s, Kz] at this ⊢; linear_combination -this
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [iterate_succ_apply', ih, h1]
      funext y v; apply sub_eq_zero.mp; apply norm_eq_zero.mp; apply le_antisymm _ (norm_nonneg _)
      have ht : Tendsto (fun n => C0 * γ ^ n * pf Kz)
        atTop (nhds 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ0) hγ1).const_mul
          C0).mul_const (pf Kz)
      refine ge_of_tendsto ht (Filter.Eventually.of_forall fun n => ?_)
      have hg := hℓ_gap hdl n; rw [hfix n, hℓd] at hg
      have hdz : (fun a b => Kz a b - 0) = Kz := by funext _ _; exact sub_zero _
      rw [hdz] at hg; exact (pz hdl y v).trans ((qh _).trans hg)
    have jb3 : ∀ {a₁ a₂}, pl a₁ → ℓ a₁ = 0 → pl a₂ → ℓ a₂ = 0 →
        (fun y v => R0 a₁ y v - R0 a₂ y v) = R0 (fun y v => a₁ y v - a₂ y v) := by
      intro a₁ a₂ ha₁ hℓ₁ ha₂ hℓ₂; let da : qa d hd := fun y v => a₁ y v - a₂ y v
      have jdk : pl (fun y v => R0 a₁ y v - R0 a₂ y v) ∧ ℓ (fun y v => R0 a₁ y v - R0 a₂ y v) = 0 :=
        ⟨(pm (hR0 ha₁ hℓ₁).1 (hR0 ha₂ hℓ₂).1).1, by
          rw [hℓ_sub (hR0 ha₁ hℓ₁).1 (hR0 ha₂ hℓ₂).1, (hR0 ha₁ hℓ₁).2.1, (hR0 ha₂ hℓ₂).2.1,
            sub_self]⟩
      have hid : (fun y v => (R0 a₁ y v - R0 a₂ y v) -
          qj hd hδ u 0 (fun p q => R0 a₁ p q - R0 a₂ p q) y v) = da := by
        funext y v; rw [(q0 hd hδ u 0).2.1]
        have i1 := (hR0 ha₁ hℓ₁).2.2.2.1 y v; have i2 := (hR0 ha₂ hℓ₂).2.2.2.1 y v
        dsimp only [da]; linear_combination i1 - i2
      have := J2 jdk.1 jdk.2; rw [hid] at this; exact this.symm
    exact ⟨R0, hR0, J2, jb3⟩
  obtain ⟨R0, hR0, J2, jb3⟩ := jk3
  let ε1 : ℝ := min (1 / 2) (1 / (16 * j6 * K))
  have hε1_pos : 0 < ε1 := lt_min (by norm_num) (by positivity)
  have hε1_half : ε1 ≤ 1 / 2 := min_le_left _ _
  have hε1_bd : ε1 ≤ 1 / (16 * j6 * K) := min_le_right _ _
  clear_value ε1
  let r₀ : ℝ := min 1 (ε1 / (8 * j6 * K))
  have hr₀_bd : r₀ ≤ ε1 / (8 * j6 * K) := min_le_right _ _
  have hr₀_pos : 0 < r₀ := lt_min zero_lt_one (by positivity)
  have jak : r₀ ≤ 1 := min_le_left _ _
  clear_value r₀
  have jlj : j6 * K * r₀ ≤ 1 / 16 := by
    calc j6 * K * r₀ ≤ j6 * K * (ε1 / (8 * j6 * K)) :=
          mul_le_mul_of_nonneg_left hr₀_bd (by positivity)
      _ = ε1 / 8 := by
          have : j6 ≠ 0 := by positivity
          have : K ≠ 0 := by positivity
          field_simp
      _ ≤ 1 / 16 := by linarith
  let Φ : ℂ → qa d hd → qa d hd := fun z w => let g : qa d hd := fun y v => 1 + w y v
    let Δg : qa d hd := fun y v => qj hd hδ u z g y v - qj hd hδ u 0 g y v
    R0 (fun y v => Q0 Δg y v - ℓ Δg * w y v)
  have hΦ_maps : ∀ {z : ℂ}, ‖z‖ ≤ r₀ → ∀ {w}, pl w → ℓ w = 0 → pf w ≤ ε1 →
      pl (Φ z w) ∧ ℓ (Φ z w) = 0 ∧ pf (Φ z w) ≤ ε1 ∧
      ((z.im = 0 ∧ ∀ y v, (w y v).im = 0) → ∀ y v, (Φ z w y v).im = 0) := by
    intro z hz w hw hℓw hwn; have hz1 : ‖z‖ ≤ 1 := hz.trans jak
    let g : qa d hd := fun y v => 1 + w y v
    have hg : pl g := (qr (pd 1) hw).1
    have hgn : pf g ≤ 2 := (qr (pd 1) hw).2.trans (by rw [wl, norm_one]; linarith)
    let Δg : qa d hd := fun y v => qj hd hδ u z g y v - qj hd hδ u 0 g y v
    have hΔg : pl Δg := (pm (ja hz1 hg).1 (ja (by simp) hg).1).1
    have hΔgn : pf Δg ≤ 2 * K * ‖z‖ := (ja hz1 hg).2.2.1.trans
      (by have := mul_le_mul_of_nonneg_left hgn (show 0 ≤ K * ‖z‖ by positivity); linarith)
    let arg : qa d hd := fun y v => Q0 Δg y v - ℓ Δg * w y v
    have jgh : pl arg := (pm (hQ0 hΔg).1 (pp _ hw).1).1
    have hℓarg : ℓ arg = 0 := by
      rw [hℓ_sub (hQ0 hΔg).1 (pp _ hw).1, (hQ0 hΔg).2.1, hℓ_smul _ hw, hℓw, mul_zero, sub_zero]
    have jme : pf arg ≤ 5 * K * ‖z‖ := by
      calc pf arg ≤ pf (Q0 Δg) + pf (fun y v => ℓ Δg * w y v) := (pm (hQ0 hΔg).1 (pp _ hw).1).2
        _ ≤ 2 * (2 * K * ‖z‖) + (2 * K * ‖z‖) * (1 / 2) :=
            add_le_add ((hQ0 hΔg).2.2.trans (by linarith))
              ((pp _ hw).2.trans (mul_le_mul ((hℓ_norm hΔg).trans hΔgn)
                (hwn.trans hε1_half) (qd w) (by positivity)))
        _ = 5 * K * ‖z‖ := by ring
    obtain ⟨hlR, hℓR, hnR, _, jcr⟩ := hR0 jgh hℓarg
    have hbd : pf (Φ z w) ≤ ε1 := by
      calc pf (R0 arg) ≤ j6 * (5 * K * r₀) := hnR.trans (mul_le_mul_of_nonneg_left
              (jme.trans (mul_le_mul_of_nonneg_left hz (by positivity))) (by linarith))
        _ ≤ j6 * (5 * K * (ε1 / (8 * j6 * K))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr₀_bd
              (by positivity)) (by linarith)
        _ = (5 / 8 : ℝ) * ε1 := by
            have : j6 ≠ 0 := by positivity
            have : K ≠ 0 := by positivity
            field_simp
        _ ≤ ε1 := by linarith
    refine ⟨hlR, hℓR, hbd, fun ⟨hzim, jba⟩ => jcr fun y v => ?_⟩
    have hgim : ∀ a b, (g a b).im = 0 := fun a b => by simp [g, jba a b]
    have hΔim : ∀ a b, (Δg a b).im = 0 := fun a b => by
      have jl2 : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hzim]
      have jgx : ∀ x : qf, (Complex.exp (z * (pg x : ℂ))).im = 0 := fun x => by
        rw [jl2, ← ofReal_intCast, ← ofReal_mul, ← ofReal_exp]; exact ofReal_im _
      have hge : ∀ p q, g p q = ((g p q).re : ℂ) := fun p q => by
        apply Complex.ext <;> simp [hgim p q]
      simp only [Δg, qj, p3, Complex.sub_im, im_sum, zero_mul, Complex.exp_zero, mul_one]
      have hs1 : ∑ x : {x : qf // x ≠ pk a},
          ((py hd hδ u x.1 a x.2 b : ℂ) * Complex.exp (z * (pg x.1 : ℂ)) *
            g x.1 (pq x.1 a x.2 b)).im = 0 :=
        sum_eq_zero fun x _ => by rw [hge]; simp [Complex.mul_im, jgx x.1]
      have hs2 : ∑ x : {x : qf // x ≠ pk a},
          ((py hd hδ u x.1 a x.2 b : ℂ) * g x.1 (pq x.1 a x.2 b)).im = 0 :=
        sum_eq_zero fun x _ => by rw [hge]; simp
      rw [hs1, hs2, sub_zero]
    have hℓΔim : (ℓ Δg).im = 0 := hℓ_real hΔg hΔim; simp [arg, Q0, hΔim y v, hℓΔim, jba y v]
  have hΦ_lip : ∀ {z : ℂ}, ‖z‖ ≤ r₀ → ∀ {w₁ w₂}, pl w₁ → ℓ w₁ = 0 → pf w₁ ≤ ε1 →
      pl w₂ → ℓ w₂ = 0 → pf w₂ ≤ ε1 →
      pf (fun y v => Φ z w₁ y v - Φ z w₂ y v) ≤ (1 / 2 : ℝ) * pf (fun y v => w₁ y v - w₂ y v) := by
    intro z hz w₁ w₂ hw₁ hℓ₁ hn₁ hw2 hℓ₂ hn2; have hz1 : ‖z‖ ≤ 1 := hz.trans jak
    let dw : qa d hd := fun y v => w₁ y v - w₂ y v
    have hdw : pl dw := (pm hw₁ hw2).1
    let Δ : qa d hd → qa d hd := fun f y v => qj hd hδ u z f y v - qj hd hδ u 0 f y v
    have hΔ : ∀ {f}, pl f → pl (Δ f) ∧ pf (Δ f) ≤ K * ‖z‖ * pf f := fun hf =>
      ⟨(pm (ja hz1 hf).1 (ja (by simp) hf).1).1, (ja hz1 hf).2.2.1⟩
    let g₁ : qa d hd := fun y v => 1 + w₁ y v
    let g₂ : qa d hd := fun y v => 1 + w₂ y v
    have hg₁ : pl g₁ := (qr (pd 1) hw₁).1; have hg₂ : pl g₂ := (qr (pd 1) hw2).1
    have hg1n : pf g₁ ≤ 2 := (qr (pd 1) hw₁).2.trans (by rw [wl, norm_one]; linarith)
    let a₁ : qa d hd := fun y v => Q0 (Δ g₁) y v - ℓ (Δ g₁) * w₁ y v
    let a₂ : qa d hd := fun y v => Q0 (Δ g₂) y v - ℓ (Δ g₂) * w₂ y v
    let da : qa d hd := fun y v => a₁ y v - a₂ y v
    have ha₁ : pl a₁ ∧ ℓ a₁ = 0 := ⟨(pm (hQ0 (hΔ hg₁).1).1 (pp _ hw₁).1).1,
      by rw [hℓ_sub (hQ0 (hΔ hg₁).1).1 (pp _ hw₁).1, (hQ0 (hΔ hg₁).1).2.1,
        hℓ_smul _ hw₁, hℓ₁, mul_zero, sub_zero]⟩
    have ha₂ : pl a₂ ∧ ℓ a₂ = 0 := ⟨(pm (hQ0 (hΔ hg₂).1).1 (pp _ hw2).1).1,
      by rw [hℓ_sub (hQ0 (hΔ hg₂).1).1 (pp _ hw2).1, (hQ0 (hΔ hg₂).1).2.1,
        hℓ_smul _ hw2, hℓ₂, mul_zero, sub_zero]⟩
    have hda : pl da ∧ ℓ da = 0 :=
      ⟨(pm ha₁.1 ha₂.1).1, by rw [hℓ_sub ha₁.1 ha₂.1, ha₁.2, ha₂.2, sub_self]⟩
    have hΔsub : (fun y v => Δ g₁ y v - Δ g₂ y v) = Δ dw := by
      funext y v; dsimp [Δ]
      have hgd : (fun a b => g₁ a b - g₂ a b) = dw := by funext a b; dsimp [g₁, g₂, dw]; ring
      rw [← hgd, (q0 hd hδ u z).2.1, (q0 hd hδ u 0).2.1]; ring
    have jkr : da = fun y v => Q0 (Δ dw) y v - (ℓ (Δ g₁) * dw y v + ℓ (Δ dw) * w₂ y v) := by
      funext y v
      have hℓd : ℓ (Δ g₁) - ℓ (Δ g₂) = ℓ (Δ dw) := by rw [← hℓ_sub (hΔ hg₁).1 (hΔ hg₂).1, hΔsub]
      dsimp [da, a₁, a₂, Q0, dw]; rw [← hℓd]
      have hpt := congrFun (congrFun hΔsub y) v; rw [← hpt]; ring
    have jmy : pf da ≤ 5 * K * r₀ * pf dw := by
      rw [jkr]
      have t1 : pf (Q0 (Δ dw)) ≤ 2 * (K * ‖z‖ * pf dw) := by
        linarith [(hQ0 (hΔ hdw).1).2.2, (hΔ hdw).2]
      have t2 : pf (fun y v => ℓ (Δ g₁) * dw y v) ≤ (5 / 2 : ℝ) * (K * ‖z‖ * pf dw) := by
        have hℓ1' : ‖ℓ (Δ g₁)‖ ≤ K * ‖z‖ * 2 := (hℓ_norm (hΔ hg₁).1).trans
          ((hΔ hg₁).2.trans (mul_le_mul_of_nonneg_left hg1n (by positivity)))
        have hm := (pp (ℓ (Δ g₁)) hdw).2.trans (mul_le_mul_of_nonneg_right hℓ1' (qd dw))
        have : 0 ≤ K * ‖z‖ * pf dw := mul_nonneg (by positivity) (qd dw)
        linarith
      have t3 : pf (fun y v => ℓ (Δ dw) * w₂ y v) ≤ (1 / 2 : ℝ) * (K * ‖z‖ * pf dw) := by
        have hℓ2' : ‖ℓ (Δ dw)‖ ≤ K * ‖z‖ * pf dw := (hℓ_norm (hΔ hdw).1).trans (hΔ hdw).2
        have hm := (pp (ℓ (Δ dw)) hw2).2.trans (mul_le_mul hℓ2' (hn2.trans hε1_half)
          (qd w₂) (mul_nonneg (by positivity) (qd dw)))
        linarith
      have hs1 := (qr (pp (ℓ (Δ g₁)) hdw).1 (pp (ℓ (Δ dw)) hw2).1).2
      have hs2 := (pm (hQ0 (hΔ hdw).1).1 (qr (pp (ℓ (Δ g₁)) hdw).1 (pp (ℓ (Δ dw)) hw2).1).1).2
      have hzr : K * ‖z‖ * pf dw ≤ K * r₀ * pf dw :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (le_of_lt hK)) (qd dw)
      linarith
    have jnw : (fun y v => Φ z w₁ y v - Φ z w₂ y v) = R0 da := jb3 ha₁.1 ha₁.2 ha₂.1 ha₂.2; rw [jnw]
    calc pf (R0 da) ≤ j6 * (5 * K * r₀ * pf dw) :=
          (hR0 hda.1 hda.2).2.2.1.trans (mul_le_mul_of_nonneg_left jmy (le_of_lt Ji))
      _ = 5 * (j6 * K * r₀) * pf dw := by ring
      _ ≤ (1 / 2 : ℝ) * pf dw := mul_le_mul_of_nonneg_right (by linarith) (qd dw)
  have jgb : ∀ z : ℂ, ‖z‖ ≤ r₀ → ∃ (w : qa d hd) (ev : ℂ),
        pl w ∧ ℓ w = 0 ∧ pf w ≤ min ε1 (4 * j6 * K * ‖z‖) ∧
        qj hd hδ u z (fun y v => 1 + w y v) = (fun y v => ev * (1 + w y v)) ∧
        ev = ℓ (qj hd hδ u z (fun y v => 1 + w y v)) ∧
        (z.im = 0 → ev.im = 0 ∧ ∀ y v, (w y v).im = 0) := by
    intro z hz; have hz1 : ‖z‖ ≤ 1 := hz.trans jak
    let seq : ℕ → qa d hd := fun n => (Φ z)^[n] (fun _ _ => 0)
    have kl : ∀ n, pl (seq n) ∧ ℓ (seq n) = 0 ∧ pf (seq n) ≤ ε1 ∧
        (z.im = 0 → ∀ y v, (seq n y v).im = 0) := by
      intro n; induction n with
      | zero => exact ⟨pd 0, hℓ_const 0, by
          change pf (fun _ _ => (0 : ℂ)) ≤ ε1; rw [wl, norm_zero]; positivity,
          fun _ _ _ => by simp [seq]⟩
      | succ n ih =>
        rw [show seq (n + 1) = Φ z (seq n) from iterate_succ_apply' _ _ _]
        obtain ⟨h1, h2, h3, h4⟩ := hΦ_maps hz ih.1 ih.2.1 ih.2.2.1
        exact ⟨h1, h2, h3, fun hzim => h4 ⟨hzim, ih.2.2.2 hzim⟩⟩
    let B := pf (seq 1)
    have hB_le : B ≤ 2 * j6 * K * ‖z‖ := by
      have h10 : (fun y : qf => fun (_ : z5 d hd y) => (1 : ℂ) + 0) = fun _ _ => 1 := by
        funext _ _; simp
      let Δ1 : qa d hd := fun y v =>
        qj hd hδ u z (fun _ _ => 1) y v - qj hd hδ u 0 (fun _ _ => 1) y v
      have hΔ1 : pl Δ1 := (pm (ja hz1 (pd 1)).1 (ja (by simp) (pd 1)).1).1
      have hΔ1n : pf Δ1 ≤ K * ‖z‖ := by simpa [wl] using (ja hz1 (pd 1)).2.2.1
      have hs1 : seq 1 = R0 (Q0 Δ1) := by change Φ z (fun _ _ => 0) = _; dsimp only [Φ]; simp [Δ1]
      change pf (seq 1) ≤ _; rw [hs1]
      calc pf (R0 (Q0 Δ1)) ≤ j6 * (2 * (K * ‖z‖)) :=
            (hR0 (hQ0 hΔ1).1 (hQ0 hΔ1).2.1).2.2.1.trans (mul_le_mul_of_nonneg_left
              ((hQ0 hΔ1).2.2.trans (mul_le_mul_of_nonneg_left hΔ1n zero_le_two))
              (le_of_lt Ji))
        _ = 2 * j6 * K * ‖z‖ := by ring
    have jo : ∀ n, pf (fun y v => seq (n + 1) y v - seq n y v) ≤ B * (1 / 2 : ℝ) ^ n := by
      intro n; induction n with
      | zero =>
        have : (fun y v => seq 1 y v - seq 0 y v) = seq 1 := by funext y v; simp [seq]
        simp [this, B]
      | succ n ih =>
        have hs2 : seq (n + 1 + 1) = Φ z (seq (n + 1)) := iterate_succ_apply' _ _ _
        have hs1 : seq (n + 1) = Φ z (seq n) := iterate_succ_apply' _ _ _
        have jdk : (fun y v => seq (n + 1 + 1) y v - seq (n + 1) y v) =
            fun y v => Φ z (seq (n + 1)) y v - Φ z (seq n) y v := by
          funext y v
          exact congrArg₂ Sub.sub (congrFun (congrFun hs2 y) v) (congrFun (congrFun hs1 y) v)
        rw [jdk]
        calc pf (fun y v => Φ z (seq (n + 1)) y v - Φ z (seq n) y v)
            ≤ (1 / 2 : ℝ) * (B * (1 / 2 : ℝ) ^ n) :=
              (hΦ_lip hz (kl (n + 1)).1 (kl (n + 1)).2.1 (kl (n + 1)).2.2.1
                (kl n).1 (kl n).2.1 (kl n).2.2.1).trans
                (mul_le_mul_of_nonneg_left ih (by norm_num))
          _ = B * (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
    obtain ⟨w, hw, kq, ji0⟩ := Wq (fun n => (kl n).1) (qd _) jo
    have jiy : (fun y v => w y v - seq 0 y v) = w := by funext y v; simp [seq]
    rw [jiy] at ji0
    have hℓw : ℓ w = 0 := by
      apply norm_eq_zero.mp; apply le_antisymm _ (norm_nonneg _)
      refine ge_of_tendsto kq (Filter.Eventually.of_forall fun n => ?_)
      have : ℓ w = -ℓ (fun y v => seq n y v - w y v) := by
        rw [hℓ_sub (kl n).1 hw, (kl n).2.1, zero_sub, neg_neg]
      rw [this, norm_neg]; exact hℓ_norm (pm (kl n).1 hw).1
    have hwn_ε : pf w ≤ ε1 := by
      have ht : Tendsto (fun n => ε1 + pf (fun y v => seq n y v - w y v))
          atTop (nhds ε1) := by simpa using tendsto_const_nhds.add kq
      refine ge_of_tendsto ht (Filter.Eventually.of_forall fun n => ?_)
      have heq : w = fun y v => seq n y v - (seq n y v - w y v) := by funext y v; ring
      conv_lhs => rw [heq]
      exact (pm (kl n).1 (pm (kl n).1 hw).1).2.trans (add_le_add_left (kl n).2.2.1 _)
    have jkf : Φ z w = w := by
      funext y v; apply sub_eq_zero.mp; apply norm_eq_zero.mp; apply le_antisymm _ (norm_nonneg _)
      have ht : Tendsto (fun n => (1 / 2 : ℝ) * pf (fun a b => seq n a b - w a b) +
          pf (fun a b => seq (n + 1) a b - w a b)) atTop (nhds 0) := by
        simpa using (kq.const_mul (1 / 2 : ℝ)).add (kq.comp (Filter.tendsto_add_atTop_nat 1))
      refine ge_of_tendsto ht (Filter.Eventually.of_forall fun n => ?_)
      have hsp : Φ z w y v - w y v = (Φ z w y v - Φ z (seq n) y v) + (seq (n + 1) y v - w y v) := by
        have hs1 : seq (n + 1) = Φ z (seq n) := iterate_succ_apply' _ _ _; rw [hs1]; ring
      rw [hsp]; have hs1' : seq (n + 1) = Φ z (seq n) := iterate_succ_apply' _ _ _
      have hdl1 : pl (fun a b => Φ z w a b - Φ z (seq n) a b) :=
        (pm (hΦ_maps hz hw hℓw hwn_ε).1 (hs1' ▸ (kl (n + 1)).1)).1
      have d1 : ‖Φ z w y v - Φ z (seq n) y v‖ ≤ (1 / 2 : ℝ) * pf (fun a b => w a b - seq n a b) :=
        (pz hdl1 y v).trans ((qh _).trans (hΦ_lip hz hw hℓw hwn_ε (kl n).1 (kl n).2.1 (kl n).2.2.1))
      have jf3 : pf (fun a b => w a b - seq n a b) = pf (fun a b => seq n a b - w a b) := by
        have jf5 : ∀ (f : qa d hd), pl f → pf (fun a b => (-1 : ℂ) * f a b) ≤ pf f := fun f hf => by
          simpa using (pp (-1 : ℂ) hf).2
        apply le_antisymm
        · simpa [show (fun a b => (-1 : ℂ) * (seq n a b - w a b)) = fun a b => w a b - seq n a b
            by funext a b; ring] using jf5 _ (pm (kl n).1 hw).1
        · simpa [show (fun a b => (-1 : ℂ) * (w a b - seq n a b)) = fun a b => seq n a b - w a b
            by funext a b; ring] using jf5 _ (pm hw (kl n).1).1
      rw [jf3] at d1; have d2 := (pz (pm (kl (n + 1)).1 hw).1 y v).trans (qh _)
      exact (norm_add_le _ _).trans (add_le_add d1 d2)
    let g : qa d hd := fun y v => 1 + w y v
    have hg : pl g := (qr (pd 1) hw).1; let ev := ℓ (qj hd hδ u z g)
    have kz : qj hd hδ u z g = fun y v => ev * g y v := by
      let Δg : qa d hd := fun y v => qj hd hδ u z g y v - qj hd hδ u 0 g y v
      have hΔg : pl Δg := (pm (ja hz1 hg).1 (ja (by simp) hg).1).1
      have jgh : pl (fun y v => Q0 Δg y v - ℓ Δg * w y v) ∧
          ℓ (fun y v => Q0 Δg y v - ℓ Δg * w y v) = 0 :=
        ⟨(pm (hQ0 hΔg).1 (pp _ hw).1).1, by rw [hℓ_sub (hQ0 hΔg).1 (pp _ hw).1, (hQ0 hΔg).2.1,
            hℓ_smul _ hw, hℓw, mul_zero, sub_zero]⟩
      have kw := (hR0 jgh.1 jgh.2).2.2.2.1
      have hℓΔ : ℓ Δg = ev - 1 := by
        rw [hℓ_sub (ja hz1 hg).1 (ja (by simp) hg).1, hℓ_inv hg,
          hℓ_add (pd 1) hw, hℓ1, hℓw, add_zero]
      funext y v; have hi := kw y v
      change Φ z w y v - qj hd hδ u 0 (Φ z w) y v = _ at hi; rw [jkf] at hi
      have hm0g : qj hd hδ u 0 g y v = 1 + qj hd hδ u 0 w y v := by
        dsimp [g]; rw [(q0 hd hδ u 0).1, Qv hd hδ u jf]
      dsimp [Q0, Δg, g] at hi ⊢; rw [hm0g, hℓΔ] at hi; linear_combination -hi
    have jgp : z.im = 0 → ev.im = 0 ∧ ∀ y v, (w y v).im = 0 := fun hzim => by
      have jba : ∀ y v, (w y v).im = 0 := fun y v => by
        apply abs_eq_zero.mp; apply le_antisymm _ (abs_nonneg _)
        refine ge_of_tendsto kq (Filter.Eventually.of_forall fun n => ?_)
        have : |(w y v).im| = |(seq n y v - w y v).im| := by simp [(kl n).2.2.2 hzim y v]
        rw [this]; exact (abs_im_le_norm _).trans ((pz (pm (kl n).1 hw).1 y v).trans (qh _))
      have jkg := congrFun (congrFun kz pb) (pr hd)
      have jl3 : (qj hd hδ u z g pb (pr hd)).im = 0 := by
        have jl2 : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hzim]
        simp only [qj, p3, im_sum]; refine sum_eq_zero fun x _ => ?_
        have h1 : (Complex.exp (z * (pg x.1 : ℂ))).im = 0 := by
          rw [jl2, ← ofReal_intCast, ← ofReal_mul, ← ofReal_exp]; exact ofReal_im _
        have h2 : (g x.1 (pq x.1 pb x.2 (pr hd))).im = 0 := by simp [g, jba]
        simp [Complex.mul_im, h1, h2]
      have hgre : 0 < (g pb (pr hd)).re := by
        have : |((w pb (pr hd)).re)| ≤ 1 / 2 := (abs_re_le_norm _).trans
            ((pz hw _ _).trans ((qh _).trans (hwn_ε.trans hε1_half)))
        simp only [g, Complex.add_re, Complex.one_re]; linarith [(abs_le.mp this).1]
      have jlp : (g pb (pr hd)).im = 0 := by simp [g, jba]
      have him := congrArg Complex.im jkg; rw [jl3, Complex.mul_im, jlp, mul_zero, zero_add] at him
      exact ⟨(mul_eq_zero.mp him.symm).resolve_right (ne_of_gt hgre), jba⟩
    exact ⟨w, ev, hw, hℓw, le_min hwn_ε (ji0.trans (by linarith)), kz, rfl, jgp⟩
  clear hΦ_maps hΦ_lip
  let d1 : qa d hd := Zi hd hδ u (fun _ _ => 1); have jn : pl d1 := (jv (pd 1)).1
  have jg7 : ∀ y v, (d1 y v).im = 0 := fun y v => by simp [d1, Zi, p3, im_sum]
  have hℓd1_zero : ℓ d1 = 0 := by
    have jj5 : (ℓ d1).im = 0 := hℓ_real jn jg7
    suffices hre0 : (ℓ d1).re = 0 from Complex.ext hre0 jj5
    let C1 := K * (1 + 4 * j6 * K); have jgt : 0 < C1 := by positivity
    have jmi : ∀ η : ℝ, |η| ≤ r₀ → 0 ≤ η * (ℓ d1).re + C1 * η ^ 2 := by
      intro η hη; have hz : ‖(η : ℂ)‖ ≤ r₀ := by simpa [Real.norm_eq_abs] using hη
      have hz1 : ‖(η : ℂ)‖ ≤ 1 := hz.trans jak
      obtain ⟨w, ev, hw, hℓw, hwn, kz, k6, jeu⟩ := jgb (η : ℂ) hz
      obtain ⟨jmo, jba⟩ := jeu (by simp)
      have hge1 : 1 ≤ ev.re := by
        let f : q7 d hd := fun y v => qz hd hδ u y v * (1 + (w y v).re)
        have Jt : ∀ y v, |(w y v).re| ≤ 1 / 2 := fun y v =>
          (abs_re_le_norm _).trans ((pz hw y v).trans
            ((qh _).trans ((le_trans hwn (min_le_left _ _)).trans hε1_half)))
        have jii : ∀ y v, pn hd δ (u - η) f y v = ev.re * f y v := fun y v => by
          have hc := congrArg Complex.re (congrFun (congrFun kz y) v)
          simp only [qj, p3, py, re_sum, Complex.mul_re, jmo,
            zero_mul, sub_zero, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
            jba, add_zero] at hc
          have Jq : (qz hd hδ u y v)⁻¹ * pn hd δ (u - η) f y v = ev.re * (1 + (w y v).re) := by
            rw [← hc, pn, mul_sum]; refine sum_congr rfl fun x _ => ?_
            have kc : Complex.exp ((η : ℂ) * (pg x.1 : ℂ)) =
                ((exp (η * (pg x.1 : ℝ)) : ℝ) : ℂ) := by
              rw [ofReal_exp]; push_cast; rfl
            rw [kc]; simp only [ofReal_re, ofReal_im, mul_zero, sub_zero]
            have : exp (-δ * q4 hd x.1 y v - u * (pg x.1 : ℝ)) * exp (η * (pg x.1 : ℝ)) =
                exp (-δ * q4 hd x.1 y v - (u - η) * (pg x.1 : ℝ)) := by
              rw [← exp_add]; congr 1; ring
            rw [← this]; ring
          have jj7 := (p7 hd hδ u).2.1.1 y v; have := congrArg (qz hd hδ u y v * ·) Jq
          dsimp [f] at this ⊢
          rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt jj7), one_mul,
            ← mul_assoc, mul_comm (qz hd hδ u y v) ev.re, mul_assoc] at this
        have ke : 0 < ev.re := by
          have hf0 : 0 < f pb (pr hd) := mul_pos ((p7 hd hδ u).2.1.1 _ _)
              (by linarith [(abs_le.mp (Jt pb (pr hd))).1])
          have hL0 : 0 < pn hd δ (u - η) f pb (pr hd) := by
            have : Nonempty {x : qf // x ≠ pk pb} := ⟨⟨pb, qk _⟩⟩
            exact Finset.sum_pos (fun x _ => mul_pos (exp_pos _) (mul_pos ((p7 hd hδ u).2.1.1 x.1 _)
                (by linarith [(abs_le.mp (Jt x.1 (pq x.1 pb x.2
                  (pr hd)))).1]))) Finset.univ_nonempty
          rw [jii] at hL0; exact pos_of_mul_pos_left hL0 (le_of_lt hf0)
        have jj : 0 < p4 hd δ u := lt_of_lt_of_le zero_lt_one (qo hd hδ u)
        have hle := zo hd hδ (u - η) (m := (p4 hd δ u)⁻¹ * (1 / 2))
          (M := p4 hd δ u * (3 / 2)) (by positivity) ke
          (fun y v => mul_le_mul (qy hd hδ u y v).1
            (by linarith [(abs_le.mp (Jt y v)).1]) (by norm_num)
            (le_of_lt ((p7 hd hδ u).2.1.1 y v)))
          (fun y v => mul_le_mul (qy hd hδ u y v).2 (by linarith [(abs_le.mp (Jt y v)).2])
            (by linarith [(abs_le.mp (Jt y v)).1]) (le_of_lt jj))
          (fun y v => le_of_eq (jii y v))
        exact (jaw (u - η)).trans hle
      have jdd : ‖ev - 1 - (η : ℂ) * ℓ d1‖ ≤ C1 * η ^ 2 := by
        let r1 : qa d hd := fun y v => qj hd hδ u (η : ℂ) (fun _ _ => 1) y v -
            qj hd hδ u 0 (fun _ _ => 1) y v - (η : ℂ) * d1 y v
        let r2 : qa d hd := fun y v => qj hd hδ u (η : ℂ) w y v - qj hd hδ u 0 w y v
        have hr1 : pl r1 := (pm (pm (ja hz1 (pd 1)).1 (ja (by simp) (pd 1)).1).1 (pp _ jn).1).1
        have hr2 : pl r2 := (pm (ja hz1 hw).1 (ja (by simp) hw).1).1
        have hid : ev - 1 - (η : ℂ) * ℓ d1 = ℓ r1 + ℓ r2 := by
          rw [k6, (q0 hd hδ u (η : ℂ)).1, hℓ_add (ja hz1 (pd 1)).1 (ja hz1 hw).1]
          have h1 : ℓ r1 = ℓ (qj hd hδ u (η : ℂ) (fun _ _ => 1)) - 1 - (η : ℂ) * ℓ d1 := by
            rw [hℓ_sub (pm (ja hz1 (pd 1)).1 (ja (by simp) (pd 1)).1).1 (pp _ jn).1,
              hℓ_sub (ja hz1 (pd 1)).1 (ja (by simp) (pd 1)).1,
              hℓ_inv (pd 1), hℓ1, hℓ_smul _ jn]
          have h2 : ℓ r2 = ℓ (qj hd hδ u (η : ℂ) w) := by
            rw [hℓ_sub (ja hz1 hw).1 (ja (by simp) hw).1, hℓ_inv hw, hℓw, sub_zero]
          rw [h1, h2]; ring
        have b1 : ‖ℓ r1‖ ≤ K * η ^ 2 := (hℓ_norm hr1).trans
          (by simpa [wl, Real.norm_eq_abs, sq_abs] using
            (ja hz1 (pd 1)).2.2.2.1)
        have b2 : ‖ℓ r2‖ ≤ K * (4 * j6 * K) * η ^ 2 := by
          refine (hℓ_norm hr2).trans ((ja hz1 hw).2.2.1.trans ?_)
          have hw_b : pf w ≤ 4 * j6 * K * |η| := by
            simpa [Real.norm_eq_abs] using le_trans hwn (min_le_right _ _)
          simpa [Real.norm_eq_abs, sq_abs] using
            (mul_le_mul_of_nonneg_left hw_b (show 0 ≤ K * |η| by positivity)).trans
              (le_of_eq (by rw [← sq_abs η]; ring))
        rw [hid]; exact (norm_add_le _ _).trans (by dsimp [C1]; linarith)
      have hre := (abs_re_le_norm _).trans jdd
      have hre1 : (ev - 1 - (η : ℂ) * ℓ d1).re = ev.re - 1 - η * (ℓ d1).re := by
        simp [Complex.sub_re, Complex.mul_re]
      rw [hre1] at hre; linarith [(abs_le.mp hre).2]
    by_contra hne
    let a := min r₀ (|(ℓ d1).re| / (2 * C1))
    have j8 : 0 < a := lt_min hr₀_pos (div_pos (abs_pos.mpr hne) (by positivity))
    have ha_r : a ≤ r₀ := min_le_left _ _
    have ha_c : C1 * a ≤ |(ℓ d1).re| / 2 := by
      calc C1 * a ≤ C1 * (|(ℓ d1).re| / (2 * C1)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt jgt)
        _ = |(ℓ d1).re| / 2 := by field_simp
    let η := if 0 ≤ (ℓ d1).re then -a else a
    have hη_abs : |η| = a := by dsimp [η]; split_ifs <;> simp [abs_of_pos j8]
    have hη_prod : η * (ℓ d1).re = -a * |(ℓ d1).re| := by
      dsimp [η]; split_ifs with h
      · rw [abs_of_nonneg h]
      · push Not at h; rw [abs_of_neg h]; ring
    have h0 := jmi η (by rw [hη_abs]; exact ha_r); rw [hη_prod, ← sq_abs, hη_abs] at h0
    have : C1 * a ^ 2 ≤ (|(ℓ d1).re| / 2) * a := by
      rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right ha_c (le_of_lt j8)
    linarith [mul_pos j8 (abs_pos.mpr hne)]
  let w1 : qa d hd := R0 d1; obtain ⟨jr, hℓw1, hw1_n, jg2, jj1⟩ := hR0 jn hℓd1_zero
  have jbu : ∀ y v, (w1 y v).im = 0 := jj1 jg7; let σ2 : ℝ := 1 / 2 + (ℓ (Zi hd hδ u w1)).re
  have hσ2_pos : 0 < σ2 := by
    obtain ⟨hp0, _, Kb, kj, jil⟩ := Pv hd hδ u jf
    let w1r : q7 d hd := fun y v => (w1 y v).re
    have jh4 : w1 = fun y v => (w1r y v : ℂ) := by
      funext y v; apply Complex.ext <;> simp [w1r, jbu y v]
    have jn9 : ∀ y v, w1r y v = ∑ x : {x : qf // x ≠ pk y}, py hd hδ u x.1 y x.2 v *
          ((pg x.1 : ℝ) + w1r x.1 (pq x.1 y x.2 v)) := fun y v => by
      have hc := congrArg Complex.re (jg2 y v)
      simp only [qj, d1, Zi, p3, zero_mul, Complex.exp_zero, mul_one, Complex.sub_re, re_sum] at hc
      have h1 : w1r y v - ∑ x : {x : qf // x ≠ pk y},
          py hd hδ u x.1 y x.2 v * w1r x.1 (pq x.1 y x.2 v) =
          ∑ x : {x : qf // x ≠ pk y}, py hd hδ u x.1 y x.2 v * (pg x.1 : ℝ) := by
        have hs1 : (∑ x : {x : qf // x ≠ pk y},
            ((py hd hδ u x.1 y x.2 v : ℂ) * w1 x.1 (pq x.1 y x.2 v)).re) =
            ∑ x : {x : qf // x ≠ pk y}, py hd hδ u x.1 y x.2 v * w1r x.1 (pq x.1 y x.2 v) :=
          sum_congr rfl fun x _ => by simp [Complex.mul_re, w1r]
        have hs2 : (∑ x : {x : qf // x ≠ pk y}, ((py hd hδ u x.1 y x.2 v : ℂ) * (pg x.1 : ℂ)).re) =
            ∑ x : {x : qf // x ≠ pk y}, py hd hδ u x.1 y x.2 v * (pg x.1 : ℝ) :=
          sum_congr rfl fun x _ => by rw [← ofReal_intCast, ← ofReal_mul, ofReal_re]
        dsimp only [w1, d1, Zi] at hs1; rw [hs1, hs2] at hc; exact hc
      rw [sub_eq_iff_eq_add.mp h1, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    let F : qa d hd := fun y v => ((∑ x : {x : qf // x ≠ pk y}, py hd hδ u x.1 y x.2 v *
        ((pg x.1 : ℝ) + w1r x.1 (pq x.1 y x.2 v) - w1r y v) ^ 2 : ℝ) : ℂ)
    let w1sq : qa d hd := fun y v => ((w1r y v ^ 2 : ℝ) : ℂ)
    have kd : pl w1sq := by
      have ku : ∀ y v, ‖w1sq y v‖ ≤ zc w1 ^ 2 := fun y v => by
        rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_re_le_norm _).trans (pz jr y v)) 2
      have ky : ∀ y v w, ‖w1sq y v - w1sq y w‖ ≤ (2 * zc w1 * wj w1) * po v w := fun y v w => by
          rw [← ofReal_sub, norm_real, Real.norm_eq_abs,
            show w1r y v ^ 2 - w1r y w ^ 2 = (w1r y v + w1r y w) * (w1r y v - w1r y w) by ring,
            abs_mul]
          have Kq : |w1r y v + w1r y w| ≤ 2 * zc w1 := (abs_add_le _ _).trans (by
            linarith [(abs_re_le_norm _).trans (pz jr y v), (abs_re_le_norm _).trans (pz jr y w)])
          have hdif : |w1r y v - w1r y w| ≤ wj w1 * po v w := by
            have hsr : w1r y v - w1r y w = (w1 y v - w1 y w).re := (Complex.sub_re _ _).symm
            rw [hsr]; exact (abs_re_le_norm (w1 y v - w1 y w)).trans (wb jr y v w)
          calc |w1r y v + w1r y w| * |w1r y v - w1r y w|
              ≤ (2 * zc w1) * (wj w1 * po v w) :=
                mul_le_mul Kq hdif (abs_nonneg _) (mul_nonneg (by norm_num) (q1 w1))
            _ = (2 * zc w1 * wj w1) * po v w := by ring
      exact ⟨_, _, sq_nonneg _, mul_nonneg (mul_nonneg (by norm_num) (q1 w1))
        (qi w1), ku, ky⟩
    have jim : F = fun y v => (1 : ℂ) + (qj hd hδ u 0 w1sq y v - w1sq y v) +
        (2 : ℂ) * Zi hd hδ u w1 y v := by
      funext y v
      have jnu : ∀ x : qf, (pg x : ℝ) ^ 2 = 1 := fun x => by unfold pg; split_ifs <;> norm_num
      have jf9 : ∑ x : {x : qf // x ≠ pk y}, py hd hδ u x.1 y x.2 v *
          ((pg x.1 : ℝ) + w1r x.1 (pq x.1 y x.2 v) - w1r y v) ^ 2 =
          1 + ((∑ x : {x : qf // x ≠ pk y}, py hd hδ u x.1 y x.2 v *
            w1r x.1 (pq x.1 y x.2 v) ^ 2) - w1r y v ^ 2) +
          2 * ∑ x : {x : qf // x ≠ pk y}, py hd hδ u x.1 y x.2 v *
            (pg x.1 : ℝ) * w1r x.1 (pq x.1 y x.2 v) := by
        have kc : ∀ x : {x : qf // x ≠ pk y}, py hd hδ u x.1 y x.2 v *
              ((pg x.1 : ℝ) + w1r x.1 (pq x.1 y x.2 v) - w1r y v) ^ 2 =
            py hd hδ u x.1 y x.2 v +
            py hd hδ u x.1 y x.2 v * w1r x.1 (pq x.1 y x.2 v) ^ 2 +
            w1r y v ^ 2 * py hd hδ u x.1 y x.2 v +
            2 * (py hd hδ u x.1 y x.2 v * (pg x.1 : ℝ) * w1r x.1 (pq x.1 y x.2 v)) -
            2 * w1r y v * (py hd hδ u x.1 y x.2 v *
              ((pg x.1 : ℝ) + w1r x.1 (pq x.1 y x.2 v))) := fun x => by
          have hc := jnu x.1
          calc py hd hδ u x.1 y x.2 v * ((pg x.1 : ℝ) + w1r x.1 (pq x.1 y x.2 v) - w1r y v) ^ 2
              = py hd hδ u x.1 y x.2 v * (pg x.1 : ℝ) ^ 2 +
                py hd hδ u x.1 y x.2 v * w1r x.1 (pq x.1 y x.2 v) ^ 2 +
                w1r y v ^ 2 * py hd hδ u x.1 y x.2 v +
                2 * (py hd hδ u x.1 y x.2 v * (pg x.1 : ℝ) * w1r x.1 (pq x.1 y x.2 v)) -
                2 * w1r y v * (py hd hδ u x.1 y x.2 v *
                  ((pg x.1 : ℝ) + w1r x.1 (pq x.1 y x.2 v))) := by ring
            _ = _ := by rw [hc, mul_one]
        simp_rw [kc, sum_sub_distrib, sum_add_distrib, ← mul_sum, Kb y v, ← jn9 y v]; ring
      dsimp only [F]; rw [jf9]
      conv_rhs => rw [jh4]
      simp [qj, Zi, p3, w1sq]
    have jc6 : pl F := by
      rw [jim]; exact (qr (qr (pd 1) (pm (pt hδ u jf kd 1).1 kd).1).1 (pp 2 (jv jr).1).1).1
    have hℓF : (ℓ F).re = 2 * σ2 := by
      have hc : ℓ F = 1 + 2 * ℓ (Zi hd hδ u w1) := by
        have jea : pl (qj hd hδ u 0 w1sq) := (pt hδ u jf kd 1).1
        have jfj : pl (Zi hd hδ u w1) := (jv jr).1
        rw [jim, hℓ_add (qr (pd 1) (pm jea kd).1).1 (pp 2 jfj).1, hℓ_add (pd 1) (pm jea kd).1,
          hℓ_sub jea kd, hℓ_inv kd, sub_self, add_zero, hℓ1, hℓ_smul 2 jfj]
      have := congrArg Complex.re hc
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, zero_mul, sub_zero] at this
      rw [this]; dsimp [σ2]; ring
    let T := pq (hd := hd) pb pb (qk pb)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, wj w1 * ((1 / 4 : ℝ) ^ m * (1 / (d : ℝ))) ≤ 1 / 2 := by
      have ht : Tendsto (fun m : ℕ => wj w1 * ((1 / 4 : ℝ) ^ m * (1 / (d : ℝ))))
          atTop (nhds 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 4 : ℝ) < 1)).mul_const (1 / (d : ℝ))).const_mul (wj w1)
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) (1 / 2) (by norm_num)
      exact ⟨N, le_of_lt (by
        have hh := hN N (le_refl N)
        have hnn : 0 ≤ wj w1 * ((1 / 4 : ℝ) ^ N * (1 / (d : ℝ))) :=
          mul_nonneg (qi w1) (by positivity)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hh)⟩
    have jmq : ∀ v : z5 d hd pb, (1 / 4 : ℝ) * Qn hd δ u ≤ (F pb (T^[m] v)).re := fun v => by
        have hfd : ∀ k, po (T^[k] (T v)) (T^[k] v) ≤ (1 / 4 : ℝ) ^ k * po (T v) v := by
          intro k; induction k with
          | zero => simp
          | succ k ih =>
            simp only [iterate_succ_apply']
            calc po (T (T^[k] (T v))) (T (T^[k] v))
                ≤ (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k * po (T v) v) := (zz (qk pb) _ _).trans
                    (mul_le_mul_of_nonneg_left ih (by norm_num))
              _ = (1 / 4 : ℝ) ^ (k + 1) * po (T v) v := by rw [pow_succ']; ring
        have kf : |w1r pb (T (T^[m] v)) - w1r pb (T^[m] v)| ≤ 1 / 2 := by
          have heq : T (T^[m] v) = T^[m] (T v) :=
            (iterate_succ_apply' T m v).symm.trans (Function.iterate_succ_apply T m v)
          rw [heq]
          exact ((abs_re_le_norm (w1 pb _ - w1 pb _)).trans (wb jr _ _ _)).trans
            ((mul_le_mul_of_nonneg_left ((hfd m).trans
              (mul_le_mul_of_nonneg_left (za _ _) (by positivity)))
              (qi w1)).trans hm)
        have hsq : (1 / 4 : ℝ) ≤ ((pg pb : ℝ) + w1r pb (T (T^[m] v)) - w1r pb (T^[m] v)) ^ 2 := by
          have h1 : (1 / 2 : ℝ) ≤ (pg pb : ℝ) + w1r pb (T (T^[m] v)) - w1r pb (T^[m] v) := by
            have : (pg pb : ℝ) = 1 := by simp [pb, pg]
            rw [this]; linarith [(abs_le.mp kf).1]
          nlinarith
        dsimp only [F, ofReal_re]
        refine le_trans ?_ (single_le_sum
          (fun x _ => mul_nonneg (le_trans (le_of_lt hp0) (kj x.1 _ x.2 _).1) (sq_nonneg _))
          (mem_univ ⟨pb, qk pb⟩))
        rw [mul_comm (1 / 4 : ℝ)]
        exact mul_le_mul (kj pb pb (qk pb) _).1 hsq
          (by norm_num) (le_trans (le_of_lt hp0) (kj _ _ _ _).1)
    have jg9 : ∀ (k : ℕ) (v : z5 d hd pb), k ≤ m → (1 / 4 : ℝ) * Qn hd δ u ^ (k + 1) ≤
          ((qj hd hδ u 0)^[k] F pb (T^[m - k] v)).re := by
      intro k; induction k with
      | zero => intro v _; simpa using jmq v
      | succ k ih =>
        intro v hk
        have jfi : ∀ (g : qa d hd) a b, (qj hd hδ u 0 g a b).re = ∑ x : {x : qf // x ≠ pk a},
              py hd hδ u x.1 a x.2 b * (g x.1 (pq x.1 a x.2 b)).re :=
          fun g a b => by unfold qj p3; simp [re_sum, Complex.mul_re]
        have jb5 : ∀ j a b, 0 ≤ ((qj hd hδ u 0)^[j] F a b).re := by
          intro j; induction j with
          | zero =>
            intro a b; dsimp only [F, iterate_zero_apply]; rw [ofReal_re]
            exact sum_nonneg fun x _ =>
              mul_nonneg (le_trans (le_of_lt hp0) (kj x.1 a x.2 b).1) (sq_nonneg _)
          | succ j ij =>
            intro a b; rw [iterate_succ_apply', jfi]
            exact sum_nonneg fun x _ =>
              mul_nonneg (le_trans (le_of_lt hp0) (kj x.1 a x.2 b).1) (ij x.1 _)
        rw [iterate_succ_apply', jfi]; let xB : {x : qf // x ≠ pk pb} := ⟨pb, qk pb⟩
        let v0 := T^[m - (k + 1)] v
        refine le_trans ?_ (single_le_sum
          (f := fun x : {x : qf // x ≠ pk pb} => py hd hδ u x.1 pb x.2 v0 *
            ((qj hd hδ u 0)^[k] F x.1 (pq x.1 pb x.2 v0)).re)
          (fun x _ => mul_nonneg (le_trans (le_of_lt hp0) (kj x.1 _ x.2 _).1)
            (jb5 k x.1 _)) (mem_univ xB))
        dsimp only [xB]
        have hT : pq pb pb (qk pb) v0 = T^[m - k] v := by
          change T (T^[m - (k + 1)] v) = T^[m - k] v
          rw [← iterate_succ_apply' T, show (m - (k + 1)).succ = m - k by omega]
        rw [hT, pow_succ, ← mul_assoc, mul_comm _ (Qn hd δ u)]
        exact mul_le_mul (kj _ _ _ _).1 (ih v (by omega)) (by positivity)
          (le_trans (le_of_lt hp0) (kj _ _ _ _).1)
    have jhp : ∀ v : z5 d hd pb,
        (1 / 4 : ℝ) * Qn hd δ u ^ (m + 1) ≤ ((qj hd hδ u 0)^[m] F pb v).re :=
      fun v => by simpa using jg9 m v (le_refl m)
    let ja8 : ℝ := (1 / 4 : ℝ) * Qn hd δ u ^ (m + 3)
    have J3 : ∀ (g : qa d hd) a b, (qj hd hδ u 0 g a b).im = ∑ x : {x : qf // x ≠ pk a},
          py hd hδ u x.1 a x.2 b * (g x.1 (pq x.1 a x.2 b)).im ∧
        (qj hd hδ u 0 g a b).re = ∑ x : {x : qf // x ≠ pk a},
          py hd hδ u x.1 a x.2 b * (g x.1 (pq x.1 a x.2 b)).re :=
      fun g a b => by unfold qj p3; simp [im_sum, re_sum, Complex.mul_im, Complex.mul_re]
    have jee : ∀ j a b, ((qj hd hδ u 0)^[j] F a b).im = 0 ∧ 0 ≤ ((qj hd hδ u 0)^[j] F a b).re := by
      intro j; induction j with
      | zero =>
        intro a b; dsimp only [F, iterate_zero_apply]
        exact ⟨ofReal_im _, by
          rw [ofReal_re]; exact sum_nonneg fun x _ =>
            mul_nonneg (le_trans (le_of_lt hp0) (kj x.1 a x.2 b).1) (sq_nonneg _)⟩
      | succ j ij =>
        intro a b; rw [iterate_succ_apply', (J3 _ a b).1, (J3 _ a b).2]
        exact ⟨sum_eq_zero fun x _ => by rw [(ij x.1 _).1, mul_zero],
          sum_nonneg fun x _ =>
            mul_nonneg (le_trans (le_of_lt hp0) (kj x.1 a x.2 b).1) (ij x.1 _).2⟩
    have jka : ∀ y v, ja8 ≤ ((qj hd hδ u 0)^[m + 2] F y v).re := fun y v => by
      obtain ⟨x0, je8, hbx0⟩ := W5 y pb
      have hs1 : ∀ w : z5 d hd x0, Qn hd δ u * ((1 / 4 : ℝ) * Qn hd δ u ^ (m + 1)) ≤
          ((qj hd hδ u 0)^[m + 1] F x0 w).re := fun w => by
        rw [iterate_succ_apply', (J3 _ x0 w).2]
        refine le_trans ?_ (single_le_sum
          (f := fun x : {x : qf // x ≠ pk x0} => py hd hδ u x.1 x0 x.2 w *
            ((qj hd hδ u 0)^[m] F x.1 (pq x.1 x0 x.2 w)).re)
          (fun x _ => mul_nonneg (le_trans (le_of_lt hp0) (kj x.1 _ x.2 _).1) (jee m x.1 _).2)
          (mem_univ ⟨pb, hbx0⟩))
        exact mul_le_mul (kj _ _ _ _).1 (jhp _) (by positivity)
          (le_trans (le_of_lt hp0) (kj _ _ _ _).1)
      rw [iterate_succ_apply', (J3 _ y v).2]
      refine le_trans ?_ (single_le_sum
        (f := fun x : {x : qf // x ≠ pk y} => py hd hδ u x.1 y x.2 v *
          ((qj hd hδ u 0)^[m + 1] F x.1 (pq x.1 y x.2 v)).re)
        (fun x _ => mul_nonneg (le_trans (le_of_lt hp0) (kj x.1 _ x.2 _).1)
          (jee (m + 1) x.1 _).2) (mem_univ ⟨x0, je8⟩))
      calc ja8 = Qn hd δ u * (Qn hd δ u * ((1 / 4 : ℝ) * Qn hd δ u ^ (m + 1))) := by
            dsimp [ja8]; ring
        _ ≤ _ := mul_le_mul (kj _ _ _ _).1 (hs1 _) (by positivity)
            (le_trans (le_of_lt hp0) (kj _ _ _ _).1)
    have hℓ_iter : ℓ ((qj hd hδ u 0)^[m + 2] F) = ℓ F := by
      have : ∀ k, ℓ ((qj hd hδ u 0)^[k] F) = ℓ F := by
        intro k; induction k with
        | zero => rfl
        | succ k ik =>
          rw [iterate_succ_apply', hℓ_inv (pt hδ u jf jc6 k).1, ik]
      exact this (m + 2)
    have jbh := hℓ_pos (pm (pt hδ u jf jc6 (m + 2)).1 (pd (ja8 : ℂ))).1 fun y v =>
      ⟨by rw [Complex.sub_im, ofReal_im, sub_zero]; exact (jee (m + 2) y v).1,
        by rw [Complex.sub_re, ofReal_re, sub_nonneg]; exact jka y v⟩
    rw [hℓ_sub (pt hδ u jf jc6 (m + 2)).1 (pd _), hℓ_iter, hℓ_const] at jbh
    simp only [Complex.sub_re, ofReal_re] at jbh; have : 0 < ja8 := by dsimp [ja8]; positivity
    linarith
  let C_w := 4 * j6 * K; let Jw := K * (1 + C_w); let jbt := j6 * (2 * K + 2 * K * C_w + Jw * C_w)
  let C3 := K + K * C_w + K * jbt; have jal : 0 < C3 := by positivity
  have jl8 : ∀ z : ℂ, ‖z‖ ≤ r₀ → ∀ w ev, pl w → ℓ w = 0 → pf w ≤ C_w * ‖z‖ →
      qj hd hδ u z (fun y v => 1 + w y v) = (fun y v => ev * (1 + w y v)) →
      ev = ℓ (qj hd hδ u z (fun y v => 1 + w y v)) →
      ‖ev - (1 + (σ2 : ℂ) * z ^ 2)‖ ≤ C3 * ‖z‖ ^ 3 := by
    intro z hz w ev hw hℓw hwn kz k6; have hz1 : ‖z‖ ≤ 1 := hz.trans jak
    have hev1 : ‖ev - 1‖ ≤ Jw * ‖z‖ ^ 2 := by
      let r1 : qa d hd := fun y v =>
        qj hd hδ u z (fun _ _ => 1) y v - qj hd hδ u 0 (fun _ _ => 1) y v - z * d1 y v
      let r2 : qa d hd := fun y v => qj hd hδ u z w y v - qj hd hδ u 0 w y v
      have hr1 : pl r1 := (pm (pm (ja hz1 (pd 1)).1 (ja (by simp) (pd 1)).1).1 (pp z jn).1).1
      have hr2 : pl r2 := (pm (ja hz1 hw).1 (ja (by simp) hw).1).1
      have hid : ev - 1 = ℓ r1 + ℓ r2 := by
        rw [k6, (q0 hd hδ u z).1, hℓ_add (ja hz1 (pd 1)).1 (ja hz1 hw).1,
          hℓ_sub (pm (ja hz1 (pd 1)).1 (ja (by simp) (pd 1)).1).1 (pp z jn).1,
          hℓ_sub (ja hz1 (pd 1)).1 (ja (by simp) (pd 1)).1,
          hℓ_inv (pd 1), hℓ1, hℓ_smul z jn, hℓd1_zero, mul_zero, sub_zero,
          hℓ_sub (ja hz1 hw).1 (ja (by simp) hw).1, hℓ_inv hw, hℓw, sub_zero]
        ring
      have b1 : ‖ℓ r1‖ ≤ K * ‖z‖ ^ 2 := (hℓ_norm hr1).trans
        (by simpa [wl] using (ja hz1 (pd 1)).2.2.2.1)
      have b2 : ‖ℓ r2‖ ≤ K * C_w * ‖z‖ ^ 2 := (hℓ_norm hr2).trans ((ja hz1 hw).2.2.1.trans (by
          have := mul_le_mul_of_nonneg_left hwn (show 0 ≤ K * ‖z‖ by positivity)
          linarith [show K * ‖z‖ * (C_w * ‖z‖) = K * C_w * ‖z‖ ^ 2 by ring]))
      rw [hid]; exact (norm_add_le _ _).trans (by dsimp [Jw]; linarith)
    let Kh : qa d hd := fun y v => w y v - z * w1 y v
    have Kd : pl Kh ∧ ℓ Kh = 0 := ⟨(pm hw (pp z jr).1).1,
        by rw [hℓ_sub hw (pp z jr).1, hℓw, hℓ_smul z jr, hℓw1, mul_zero, sub_zero]⟩
    have jhq : pf Kh ≤ jbt * ‖z‖ ^ 2 := by
      let t1 : qa d hd := fun y v =>
        qj hd hδ u z (fun _ _ => 1) y v - qj hd hδ u 0 (fun _ _ => 1) y v - z * d1 y v
      let t2 : qa d hd := fun y v => qj hd hδ u z w y v - qj hd hδ u 0 w y v
      have ht1 : pl t1 := (pm (pm (ja hz1 (pd 1)).1 (ja (by simp) (pd 1)).1).1 (pp z jn).1).1
      have ht2 : pl t2 := (pm (ja hz1 hw).1 (ja (by simp) hw).1).1
      let rhs : qa d hd := fun y v => Q0 t1 y v + Q0 t2 y v - (ev - 1) * w y v
      have hid : (fun y v => Kh y v - qj hd hδ u 0 Kh y v) = rhs := by
        funext y v; have he := congrFun (congrFun kz y) v
        have jnv := jg2 y v
        have hℓt : ℓ t1 + ℓ t2 = ev - 1 := by
          rw [hℓ_sub (pm (ja hz1 (pd 1)).1 (ja (by simp) (pd 1)).1).1 (pp z jn).1,
            hℓ_sub (ja hz1 (pd 1)).1 (ja (by simp) (pd 1)).1,
            hℓ_inv (pd 1), hℓ1, hℓ_smul z jn, hℓd1_zero, mul_zero, sub_zero,
            hℓ_sub (ja hz1 hw).1 (ja (by simp) hw).1, hℓ_inv hw, hℓw, sub_zero,
            k6, (q0 hd hδ u z).1,
            hℓ_add (ja hz1 (pd 1)).1 (ja hz1 hw).1]
          ring
        rw [(q0 hd hδ u z).1] at he
        have hm01 : qj hd hδ u 0 (fun _ _ => 1) y v = 1 := by rw [Qv hd hδ u jf]
        change w y v - z * w1 y v - qj hd hδ u 0 Kh y v =
          (qj hd hδ u z (fun _ _ => 1) y v - qj hd hδ u 0 (fun _ _ => 1) y v - z * d1 y v - ℓ t1) +
          (qj hd hδ u z w y v - qj hd hδ u 0 w y v - ℓ t2) - (ev - 1) * w y v
        dsimp only [Kh, w1] at he jnv ⊢; rw [(q0 hd hδ u 0).2.1, (q0 hd hδ u 0).2.2, hm01]
        linear_combination -he - z * jnv + hℓt
      have jbb : pl rhs ∧ ℓ rhs = 0 := by
        have hm1 : pl (qj hd hδ u 0 Kh) := (pt hδ u jf Kd.1 1).1; rw [← hid]
        exact ⟨(pm Kd.1 hm1).1, by rw [hℓ_sub Kd.1 hm1, hℓ_inv Kd.1, sub_self]⟩
      have hrw := J2 Kd.1 Kd.2; rw [hid] at hrw; rw [← hrw]
      have b1 : pf (Q0 t1) ≤ 2 * K * ‖z‖ ^ 2 := (hQ0 ht1).2.2.trans (by
          have := (ja hz1 (pd 1)).2.2.2.1
          rw [wl, norm_one, mul_one] at this; linarith)
      have b2 : pf (Q0 t2) ≤ 2 * K * C_w * ‖z‖ ^ 2 := (hQ0 ht2).2.2.trans (by
        have h1 := (ja hz1 hw).2.2.1.trans
          (mul_le_mul_of_nonneg_left hwn (show 0 ≤ K * ‖z‖ by positivity))
        linarith [show K * ‖z‖ * (C_w * ‖z‖) = K * C_w * ‖z‖ ^ 2 by ring])
      have b3 : pf (fun y v => (ev - 1) * w y v) ≤ Jw * C_w * ‖z‖ ^ 2 := by
        refine (pp _ hw).2.trans ?_
        have h1 : ‖ev - 1‖ * pf w ≤ (Jw * ‖z‖ ^ 2) * (C_w * 1) :=
          mul_le_mul hev1 (hwn.trans (mul_le_mul_of_nonneg_left hz1 (by positivity)))
            (qd w) (by positivity)
        linarith [show (Jw * ‖z‖ ^ 2) * (C_w * 1) = Jw * C_w * ‖z‖ ^ 2 by ring]
      have brhs : pf rhs ≤ (2 * K + 2 * K * C_w + Jw * C_w) * ‖z‖ ^ 2 := by
        have s1 := (qr (hQ0 ht1).1 (hQ0 ht2).1).2
        have s2 := (pm (qr (hQ0 ht1).1 (hQ0 ht2).1).1 (pp (ev - 1) hw).1).2
        linarith [b1, b2, b3, s1, s2]
      exact (hR0 jbb.1 jbb.2).2.2.1.trans ((mul_le_mul_of_nonneg_left brhs (le_of_lt Ji)).trans
          (le_of_eq (by dsimp [jbt]; ring)))
    have hℓdw1_eq : (σ2 : ℂ) = 1 / 2 + ℓ (Zi hd hδ u w1) := by
      have him : (ℓ (Zi hd hδ u w1)).im = 0 := hℓ_real (jv jr).1 fun y v => by
        simp only [Zi, p3, im_sum]; exact sum_eq_zero fun x _ => by simp [Complex.mul_im, jbu]
      apply Complex.ext <;> simp [σ2, him]
    let e1 : qa d hd := fun y v =>
      qj hd hδ u z (fun _ _ => 1) y v - qj hd hδ u 0 (fun _ _ => 1) y v -
        z * d1 y v - (z ^ 2 / 2) * qj hd hδ u 0 (fun _ _ => 1) y v
    let e2 : qa d hd := fun y v => qj hd hδ u z w y v - qj hd hδ u 0 w y v - z * Zi hd hδ u w y v
    let e3 : qa d hd := Zi hd hδ u Kh
    have he1 : pl e1 := (pm (pm (pm (ja hz1 (pd 1)).1 (ja (by simp) (pd 1)).1).1
      (pp z jn).1).1
      (pp (z ^ 2 / 2) (ja (by simp) (pd 1)).1).1).1
    have he2 : pl e2 := (pm (pm (ja hz1 hw).1 (ja (by simp) hw).1).1
      (pp z (jv hw).1).1).1
    have he3 : pl e3 := (jv Kd.1).1
    have jej : Zi hd hδ u Kh = fun y v => Zi hd hδ u w y v - z * Zi hd hδ u w1 y v := by
      funext y v; simp only [Zi, p3, Kh, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have hid : ev - (1 + (σ2 : ℂ) * z ^ 2) = ℓ e1 + ℓ e2 + z * ℓ e3 := by
      have hl1 : ℓ e1 = ℓ (qj hd hδ u z (fun _ _ => 1)) - 1 - z ^ 2 / 2 := by
        rw [hℓ_sub _ (pp _ (ja (by simp) (pd 1)).1).1,
          hℓ_sub _ (pp z jn).1,
          hℓ_sub (ja hz1 (pd 1)).1 (ja (by simp) (pd 1)).1,
          hℓ_inv (pd 1), hℓ1, hℓ_smul z jn, hℓd1_zero, mul_zero, sub_zero,
          hℓ_smul, hℓ_inv (pd 1), hℓ1, mul_one]
        · exact (ja (by simp) (pd 1)).1
        · exact (pm (ja hz1 (pd 1)).1 (ja (by simp) (pd 1)).1).1
        · exact (pm (pm (ja hz1 (pd 1)).1 (ja (by simp) (pd 1)).1).1 (pp z jn).1).1
      have hl2 : ℓ e2 = ℓ (qj hd hδ u z w) - z * ℓ (Zi hd hδ u w) := by
        rw [hℓ_sub (pm (ja hz1 hw).1 (ja (by simp) hw).1).1
            (pp z (jv hw).1).1,
          hℓ_sub (ja hz1 hw).1 (ja (by simp) hw).1, hℓ_inv hw, hℓw, sub_zero,
          hℓ_smul z (jv hw).1]
      have hl3 : ℓ e3 = ℓ (Zi hd hδ u w) - z * ℓ (Zi hd hδ u w1) := by
        change ℓ (Zi hd hδ u Kh) = _
        rw [jej, hℓ_sub (jv hw).1 (pp z (jv jr).1).1, hℓ_smul z (jv jr).1]
      rw [hl1, hl2, hl3, hℓdw1_eq, k6, (q0 hd hδ u z).1, hℓ_add (ja hz1 (pd 1)).1 (ja hz1 hw).1]
      ring
    have b1 : ‖ℓ e1‖ ≤ K * ‖z‖ ^ 3 := (hℓ_norm he1).trans
      (by simpa [wl] using (ja hz1 (pd 1)).2.2.2.2)
    have b2 : ‖ℓ e2‖ ≤ K * C_w * ‖z‖ ^ 3 := (hℓ_norm he2).trans ((ja hz1 hw).2.2.2.1.trans (by
        have := mul_le_mul_of_nonneg_left hwn (show 0 ≤ K * ‖z‖ ^ 2 by positivity)
        linarith [show K * ‖z‖ ^ 2 * (C_w * ‖z‖) = K * C_w * ‖z‖ ^ 3 by ring]))
    have b3 : ‖z * ℓ e3‖ ≤ K * jbt * ‖z‖ ^ 3 := by
      rw [norm_mul]
      have := mul_le_mul_of_nonneg_left ((hℓ_norm he3).trans
        ((jv Kd.1).2.trans (mul_le_mul_of_nonneg_left jhq (le_of_lt hK))))
        (norm_nonneg z)
      linarith [show ‖z‖ * (K * (jbt * ‖z‖ ^ 2)) = K * jbt * ‖z‖ ^ 3 by ring]
    have jkd : K * ‖z‖ ^ 3 + K * C_w * ‖z‖ ^ 3 + K * jbt * ‖z‖ ^ 3 = C3 * ‖z‖ ^ 3 := by
      dsimp only [C3]; ring
    rw [hid]
    exact (norm_add₃_le.trans (add_le_add (add_le_add b1 b2) b3)).trans (le_of_eq jkd)
  have J0 : 0 < C_w := mul_pos (mul_pos (by norm_num) Ji) hK
  have hCw_d : 4 * j6 * K = C_w := rfl
  clear_value j6 d1 w1 σ2 C_w Jw jbt C3
  refine ⟨ℓ, C0, γ, r₀, σ2, C_w, C3, hC0, hγ0, hγ1, hr₀_pos, jak, hσ2_pos, J0, jal,
    hℓ1, hℓ_add, hℓ_smul, hℓ_sub, hℓ_norm, hℓ_inv, hℓ_gap, fun z hz => ?_⟩
  obtain ⟨w, ev, hw, hℓw, hwn, kz, k6, _⟩ := jgb z hz
  have hw1 : pf w ≤ C_w * ‖z‖ := by
    have := le_trans hwn (min_le_right _ _); rwa [hCw_d] at this
  have hw2 : pf w ≤ 1 / 2 := (le_trans hwn (min_le_left _ _)).trans hε1_half
  exact ⟨w, ev, hw, hℓw, hw1, hw2, kz, jl8 z hz w ev hw hℓw hw1 kz k6⟩

private theorem Wt {d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ : 0 < δ) (u : ℝ)
    (jf : qe hd δ u = 1) (jaw : ∀ u' : ℝ, 1 ≤ qe hd δ u') :
    ∃ (θ0 σ2 C_α C_err γ1 : ℝ) (jh αF : ℝ → ℂ), 0 < θ0 ∧ θ0 ≤ min 1 (pi / 2) ∧
      0 < σ2 ∧ 0 < C_α ∧ 0 < C_err ∧ 0 < γ1 ∧ γ1 < 1 ∧
      (∀ θ : ℝ, |θ| ≤ θ0 → ‖jh θ - (1 - ((σ2 * θ ^ 2 : ℝ) : ℂ))‖ ≤ (σ2 / 4) * θ ^ 2 ∧
        |(jh θ).im| ≤ C_α * |θ| ^ 3 ∧
        ‖αF θ‖ ≤ min (1 / 4) (C_α * |θ|) ∧
        ∀ n : ℕ, ‖(qj hd hδ u (I * (θ : ℂ)))^[n] (fun _ _ => 1) pb (pr hd) -
            jh θ ^ n * (1 + αF θ)‖ ≤ C_err * γ1 ^ n) := by
  obtain ⟨ℓ, C0, γ, r₀, σ2, C_w, C3, hC0, hγ0, hγ1, hr₀_pos, jak, hσ2_pos, J0, jal,
    hℓ1, hℓ_add, hℓ_smul, hℓ_sub, hℓ_norm, hℓ_inv, hℓ_gap, hloc⟩ := Wt0 hd hδ u jf jaw
  obtain ⟨hK, _, ja⟩ := Wa hd hδ u jf
  let K := 3 * (4 * Pu d hd δ u + 2)
  obtain ⟨N0, jcv, hN0⟩ : ∃ N0 : ℕ, 1 ≤ N0 ∧ C0 * γ ^ N0 ≤ 1 / 4 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (le_of_lt hγ0) hγ1).const_mul C0))
      (1 / 4) (by norm_num)
    refine ⟨N + 1, by omega, le_of_lt ?_⟩
    have hh := hN (N + 1) (by omega)
    rwa [Real.dist_eq, mul_zero, sub_zero, abs_of_pos (by positivity)] at hh
  let K_S := 3 * K + 1; have jmx : 1 < K_S := by dsimp [K_S]; linarith
  let γ1 : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / (N0 : ℝ))
  have hγ1_pos : 0 < γ1 := rpow_pos_of_pos (by norm_num) _
  have hγ1_lt : γ1 < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have hγ1_pow : γ1 ^ N0 = 1 / 2 := by
    dsimp [γ1]; rw [← rpow_natCast, ← rpow_mul (by norm_num),
      one_div_mul_cancel (by positivity), rpow_one]
  clear_value γ1
  let ρ_gap := (1 - γ1) / 2; have hρ_gap : 0 < ρ_gap := by dsimp [ρ_gap]; linarith
  have jcs : 0 < K_S := lt_trans zero_lt_one jmx
  have jmv : (0 : ℝ) < (N0 : ℝ) := by exact_mod_cast jcv
  let jb2 : ℝ := K_S ^ N0 / γ1 ^ N0
  have jbs : 0 < jb2 := div_pos (pow_pos jcs N0) (pow_pos hγ1_pos N0); let C_β : ℝ := K * jb2 * C_w
  have hCβ_pos : 0 < C_β := mul_pos (mul_pos hK jbs) J0
  let C_α0 : ℝ := C_β / ((γ1 + ρ_gap) * ρ_gap)
  have hCα0_pos : 0 < C_α0 := div_pos hCβ_pos (mul_pos (add_pos hγ1_pos hρ_gap) hρ_gap)
  let C_α : ℝ := C3 + C_α0 + C_w + C_α0 * C_w + 1
  have hCα_pos : 0 < C_α := add_pos (add_pos (add_pos (add_pos jal hCα0_pos)
    J0) (mul_pos hCα0_pos J0)) one_pos
  let θ0 : ℝ := min (min r₀ (min 1 (pi / 2)))
    (min (min (σ2 / (4 * C3)) (1 / (4 * ((N0 : ℝ) * K_S ^ N0))))
      (min (sqrt (ρ_gap / (2 * σ2))) (1 / (4 * C_α))))
  have hθ0_pos : 0 < θ0 :=
    lt_min (lt_min hr₀_pos (lt_min zero_lt_one (div_pos pi_pos (by norm_num))))
      (lt_min (lt_min (div_pos hσ2_pos (mul_pos (by norm_num) jal))
        (div_pos one_pos (mul_pos (by norm_num) (mul_pos jmv (pow_pos jcs N0)))))
        (lt_min (Real.sqrt_pos.mpr (div_pos hρ_gap (mul_pos (by norm_num) hσ2_pos)))
          (div_pos one_pos (mul_pos (by norm_num) hCα_pos))))
  have hθ0_r : θ0 ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hθ0_min1 : θ0 ≤ min 1 (pi / 2) := (min_le_left _ _).trans (min_le_right _ _)
  have hθ0_cub : θ0 ≤ σ2 / (4 * C3) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hθ0_S : θ0 ≤ 1 / (4 * ((N0 : ℝ) * K_S ^ N0)) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hθ0_lam : θ0 ≤ sqrt (ρ_gap / (2 * σ2)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθ0_α : θ0 ≤ 1 / (4 * C_α) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  clear_value θ0
  have hfor_θ : ∀ θ : ℝ, |θ| ≤ θ0 → ∃ (ev α : ℂ),
        ‖ev - (1 - ((σ2 * θ ^ 2 : ℝ) : ℂ))‖ ≤ (σ2 / 4) * θ ^ 2 ∧
        |ev.im| ≤ C_α * |θ| ^ 3 ∧
        ‖α‖ ≤ min (1 / 4) (C_α * |θ|) ∧
        ∀ n : ℕ, ‖(qj hd hδ u (I * (θ : ℂ)))^[n] (fun _ _ => 1) pb (pr hd) -
            ev ^ n * (1 + α)‖ ≤ (2 * jb2 + 2 * C_α0) * γ1 ^ n := by
    intro θ hθ; let z : ℂ := I * (θ : ℂ)
    have k8 : ‖z‖ = |θ| := by simp [z]
    have jk9 : ‖z‖ ≤ r₀ := k8.le.trans (hθ.trans hθ0_r); have hz1 : ‖z‖ ≤ 1 := jk9.trans jak
    obtain ⟨w, ev, hw, hℓw, jg6', jey, kz, jku⟩ := hloc z jk9
    have jg6 : pf w ≤ C_w * |θ| := by rwa [k8] at jg6'
    have jmd : (1 : ℂ) + (σ2 : ℂ) * z ^ 2 = 1 - ((σ2 * θ ^ 2 : ℝ) : ℂ) := by
      dsimp [z]; rw [mul_pow, Complex.I_sq]; push_cast; ring
    rw [jmd, k8] at jku
    have jec : ‖ev - (1 - ((σ2 * θ ^ 2 : ℝ) : ℂ))‖ ≤ (σ2 / 4) * θ ^ 2 := by
      refine jku.trans ?_
      have hc1 : C3 * |θ| ≤ σ2 / 4 := by
        calc C3 * |θ| ≤ C3 * (σ2 / (4 * C3)) :=
              mul_le_mul_of_nonneg_left (hθ.trans hθ0_cub) (le_of_lt jal)
          _ = σ2 / 4 := by have := ne_of_gt jal; field_simp
      calc C3 * |θ| ^ 3 = (C3 * |θ|) * θ ^ 2 := by rw [pow_succ', sq_abs, mul_assoc]
        _ ≤ (σ2 / 4) * θ ^ 2 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg θ)
    have jle : |ev.im| ≤ C_α * |θ| ^ 3 := by
      have h1 : |ev.im| = |(ev - (1 - ((σ2 * θ ^ 2 : ℝ) : ℂ))).im| := by
        rw [Complex.sub_im, Complex.sub_im, Complex.one_im, ofReal_im, sub_zero, sub_zero]
      rw [h1]; refine ((abs_im_le_norm _).trans jku).trans ?_
      exact mul_le_mul_of_nonneg_right
        (by linarith [add_pos (add_pos hCα0_pos J0) (mul_pos hCα0_pos J0)])
        (by positivity)
    have jir : γ1 + ρ_gap ≤ ‖ev‖ := by
      have jcn : σ2 * θ ^ 2 ≤ ρ_gap / 2 := by
        have h1 : θ ^ 2 ≤ ρ_gap / (2 * σ2) := by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg θ) (hθ.trans hθ0_lam) 2).trans
            (le_of_eq (sq_sqrt (le_of_lt (div_pos hρ_gap (mul_pos (by norm_num) hσ2_pos)))))
        have := mul_le_mul_of_nonneg_left h1 (le_of_lt hσ2_pos)
        have heq : σ2 * (ρ_gap / (2 * σ2)) = ρ_gap / 2 := by
          have := ne_of_gt hσ2_pos; field_simp
        rwa [heq] at this
      have hre : 1 - (5 / 4 : ℝ) * (σ2 * θ ^ 2) ≤ ev.re := by
        have := (abs_le.mp ((abs_re_le_norm _).trans jec)).1
        simp only [Complex.sub_re, Complex.one_re, ofReal_re] at this; linarith
      have : γ1 + ρ_gap ≤ ev.re := by dsimp [ρ_gap] at jcn ⊢; linarith
      exact this.trans ((le_abs_self _).trans (abs_re_le_norm ev))
    let g : qa d hd := fun y v => 1 + w y v
    have hg : pl g := (qr (pd 1) hw).1
    have hgn : pf g ≤ 2 := (qr (pd 1) hw).2.trans (by rw [wl, norm_one]; linarith)
    let S : qa d hd → qa d hd := fun r y v => qj hd hδ u z r y v - ℓ (qj hd hδ u z r) * g y v
    have J6 : ∀ {r}, pl r → ℓ r = 0 → pl (S r) ∧ ℓ (S r) = 0 ∧ pf (S r) ≤ K_S * pf r ∧
        pf (fun y v => S r y v - qj hd hδ u 0 r y v) ≤ K_S * |θ| * pf r := by
      intro r hr hℓr; have hmr := ja hz1 hr
      have hSl : pl (S r) := (pm hmr.1 (pp _ hg).1).1
      have hSℓ : ℓ (S r) = 0 := by
        rw [hℓ_sub hmr.1 (pp _ hg).1, hℓ_smul _ hg,
          hℓ_add (pd 1) hw, hℓ1, hℓw, add_zero, mul_one, sub_self]
      have hSn : pf (S r) ≤ K_S * pf r := (pm hmr.1 (pp _ hg).1).2.trans (by
          have b1 := hmr.2.1
          have b2 := (pp (ℓ (qj hd hδ u z r)) hg).2.trans
            (mul_le_mul ((hℓ_norm hmr.1).trans b1) hgn (qd g) (mul_nonneg (le_of_lt hK) (qd r)))
          dsimp [K_S]; linarith [qd r])
      have hSd : pf (fun y v => S r y v - qj hd hδ u 0 r y v) ≤ K_S * |θ| * pf r := by
        let Δr : qa d hd := fun y v => qj hd hδ u z r y v - qj hd hδ u 0 r y v
        have hΔr : pl Δr := (pm hmr.1 (ja (by simp) hr).1).1
        have hΔrn : pf Δr ≤ K * |θ| * pf r := by simpa [k8] using hmr.2.2.1
        have hℓΔr : ℓ Δr = ℓ (qj hd hδ u z r) := by
          rw [hℓ_sub hmr.1 (ja (by simp) hr).1, hℓ_inv hr, hℓr, sub_zero]
        have heq : (fun y v => S r y v - qj hd hδ u 0 r y v) =
            fun y v => Δr y v - ℓ Δr * g y v := by
          funext y v; dsimp only [S, Δr]; rw [hℓΔr]; ring
        rw [heq]; refine (pm hΔr (pp _ hg).1).2.trans ?_
        have hθr : 0 ≤ |θ| * pf r := mul_nonneg (abs_nonneg θ) (qd r)
        have b2 := (pp (ℓ Δr) hg).2.trans (mul_le_mul ((hℓ_norm hΔr).trans hΔrn) hgn (qd g)
          (by rw [mul_assoc]; exact mul_nonneg (le_of_lt hK) hθr))
        have : (K + 2 * K) * (|θ| * pf r) ≤ (3 * K + 1) * (|θ| * pf r) :=
          mul_le_mul_of_nonneg_right (by linarith) hθr
        change _ ≤ (3 * K + 1) * |θ| * pf r; linarith
      exact ⟨hSl, hSℓ, hSn, hSd⟩
    have jk2 : ∀ {f1 f2}, pl f1 → pl f2 →
        S (fun y v => f1 y v - f2 y v) = fun y v => S f1 y v - S f2 y v := fun hf₁ hf2 => by
      funext y v; dsimp only [S]
      rw [(q0 hd hδ u z).2.1, hℓ_sub (ja hz1 hf₁).1 (ja hz1 hf2).1]; ring
    have jy : ∀ k {r}, pl r → ℓ r = 0 →
        pl (S^[k] r) ∧ ℓ (S^[k] r) = 0 ∧ pf (S^[k] r) ≤ K_S ^ k * pf r := by
      intro k; induction k with
      | zero => intro r hr hℓr; exact ⟨hr, hℓr, by simp⟩
      | succ k ik =>
        intro r hr hℓr; rw [iterate_succ_apply']; obtain ⟨hl, hℓk, hnk⟩ := ik hr hℓr
        obtain ⟨hl', hℓ', hn', _⟩ := J6 hl hℓk
        exact ⟨hl', hℓ', hn'.trans ((mul_le_mul_of_nonneg_left hnk (by positivity)).trans
          (le_of_eq (by rw [pow_succ']; ring)))⟩
    have jnq : ∀ {r}, pl r → ℓ r = 0 → pf (S^[N0] r) ≤ (1 / 2 : ℝ) * pf r := by
      have jis : ∀ k {r}, pl r → ℓ r = 0 → pf (fun y v => S^[k] r y v - (qj hd hδ u 0)^[k] r y v) ≤
            (k : ℝ) * K_S ^ k * |θ| * pf r := by
        intro k; induction k with
        | zero => intro r _ _; simp [wl]
        | succ k ik =>
          intro r hr hℓr; rw [iterate_succ_apply', iterate_succ_apply']; have hSk := jy k hr hℓr
          have hMk := pt hδ u jf hr k
          have hMℓ : ℓ ((qj hd hδ u 0)^[k] r) = 0 := by
            clear ik hSk hMk; induction k with
            | zero => exact hℓr
            | succ j ij =>
              rw [iterate_succ_apply', hℓ_inv (pt hδ u jf hr j).1, ij]
          have jnk : pf ((qj hd hδ u 0)^[k] r) ≤ K_S ^ k * pf r := by
            clear ik hSk hMk hMℓ; induction k with
            | zero => simp
            | succ j ij =>
              rw [iterate_succ_apply']
              exact ((ja (by simp) (pt hδ u jf hr j).1).2.1.trans
                (mul_le_mul (show K ≤ K_S by dsimp [K_S]; linarith) ij (qd _)
                  (by positivity))).trans (le_of_eq (by rw [pow_succ']; ring))
          let d_k : qa d hd := fun y v => S^[k] r y v - (qj hd hδ u 0)^[k] r y v
          have hdk : pl d_k ∧ ℓ d_k = 0 :=
            ⟨(pm hSk.1 hMk.1).1, by rw [hℓ_sub hSk.1 hMk.1, hSk.2.1, hMℓ, sub_self]⟩
          have hsp : (fun y v => S (S^[k] r) y v - qj hd hδ u 0 ((qj hd hδ u 0)^[k] r) y v) =
              fun y v => S d_k y v + (S ((qj hd hδ u 0)^[k] r) y v -
                  qj hd hδ u 0 ((qj hd hδ u 0)^[k] r) y v) := by
            rw [jk2 hSk.1 hMk.1]; funext y v; ring
          rw [hsp]
          have b1 : pf (S d_k) ≤ (k : ℝ) * K_S ^ (k + 1) * |θ| * pf r :=
            ((J6 hdk.1 hdk.2).2.2.1.trans
              (mul_le_mul_of_nonneg_left (ik hr hℓr) (by positivity))).trans
              (le_of_eq (by rw [pow_succ']; ring))
          have b2 : pf (fun y v => S ((qj hd hδ u 0)^[k] r) y v -
              qj hd hδ u 0 ((qj hd hδ u 0)^[k] r) y v) ≤
              K_S ^ (k + 1) * |θ| * pf r :=
            ((J6 hMk.1 hMℓ).2.2.2.trans (mul_le_mul_of_nonneg_left jnk (by positivity))).trans
              (le_of_eq (by rw [pow_succ']; ring))
          exact (qr (J6 hdk.1 hdk.2).1 (pm (J6 hMk.1 hMℓ).1 (pt hδ u jf hMk.1 1).1).1).2.trans
            ((add_le_add b1 b2).trans (le_of_eq (by push_cast; ring)))
      intro r hr hℓr
      have heq : S^[N0] r = fun y v =>
          (S^[N0] r y v - (qj hd hδ u 0)^[N0] r y v) + (qj hd hδ u 0)^[N0] r y v := by
        funext y v; ring
      have b1 : pf (fun y v => S^[N0] r y v - (qj hd hδ u 0)^[N0] r y v) ≤ (1 / 4 : ℝ) * pf r := by
        refine (jis N0 hr hℓr).trans (mul_le_mul_of_nonneg_right ?_ (qd r))
        calc (N0 : ℝ) * K_S ^ N0 * |θ|
            ≤ (N0 : ℝ) * K_S ^ N0 * (1 / (4 * ((N0 : ℝ) * K_S ^ N0))) :=
              mul_le_mul_of_nonneg_left (hθ.trans hθ0_S) (by positivity)
          _ = 1 / 4 := by field_simp
      have b2 : pf ((qj hd hδ u 0)^[N0] r) ≤ (1 / 4 : ℝ) * pf r := by
        have hg0 := hℓ_gap hr N0; rw [hℓr] at hg0
        simpa [sub_zero] using hg0.trans (mul_le_mul_of_nonneg_right hN0 (qd r))
      conv_lhs => rw [heq]
      exact (qr (pm (jy N0 hr hℓr).1 (pt hδ u jf hr N0).1).1
        (pt hδ u jf hr N0).1).2.trans (by linarith)
    have jbp : ∀ n {r}, pl r → ℓ r = 0 →
        pf (S^[n] r) ≤ jb2 * γ1 ^ n * pf r := fun n {r} hr hℓr => by
      have hq : ∀ q {f}, pl f → ℓ f = 0 → pf (S^[q * N0] f) ≤ (1 / 2 : ℝ) ^ q * pf f := by
        intro q; induction q with
        | zero => intros; simp
        | succ q iq =>
          intro f hf hℓf; rw [show (q + 1) * N0 = N0 + q * N0 by ring, iterate_add_apply]
          have hqf := jy (q * N0) hf hℓf
          exact (jnq hqf.1 hqf.2.1).trans ((mul_le_mul_of_nonneg_left (iq hf hℓf)
            (by norm_num)).trans (le_of_eq (by rw [pow_succ']; ring)))
      have jdr : n = (n / N0) * N0 + n % N0 := (Nat.div_add_mod' n N0).symm
      have jho : n % N0 < N0 := Nat.mod_lt n jcv
      conv_lhs => rw [jdr, add_comm, iterate_add_apply]
      have hqV := jy ((n / N0) * N0) hr hℓr
      calc pf (S^[n % N0] (S^[(n / N0) * N0] r))
          ≤ K_S ^ (n % N0) * ((1 / 2 : ℝ) ^ (n / N0) * pf r) :=
            (jy (n % N0) hqV.1 hqV.2.1).2.2.trans
              (mul_le_mul_of_nonneg_left (hq (n / N0) hr hℓr) (by positivity))
        _ ≤ K_S ^ N0 * ((γ1 ^ N0) ^ (n / N0) * pf r) := by
            rw [hγ1_pow]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (le_of_lt jmx) (le_of_lt jho)) (mul_nonneg (by positivity) (qd r))
        _ = (K_S ^ N0 / γ1 ^ (n % N0)) * γ1 ^ n * pf r := by
            have h0 : γ1 ^ (n % N0) ≠ 0 := pow_ne_zero _ (ne_of_gt hγ1_pos)
            have h1 : γ1 ^ n = γ1 ^ (n / N0 * N0) * γ1 ^ (n % N0) := by rw [← pow_add, ← jdr]
            rw [← pow_mul, mul_comm N0, h1, div_mul_eq_mul_div, mul_div_assoc,
              mul_div_cancel_right₀ _ h0, mul_assoc]
        _ ≤ jb2 * γ1 ^ n * pf r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_of_le_one (le_of_lt hγ1_pos) (le_of_lt hγ1_lt) (le_of_lt jho)))
              (by positivity)) (qd r)
    let nw : qa d hd := fun y v => (-1 : ℂ) * w y v
    have hnw : pl nw ∧ ℓ nw = 0 ∧ pf nw ≤ pf w :=
      ⟨(pp (-1) hw).1, by rw [hℓ_smul (-1) hw, hℓw, mul_zero],
        by have h0 := (pp (-1 : ℂ) hw).2; rwa [norm_neg, norm_one, one_mul] at h0⟩
    let βs : ℕ → ℂ := fun j => ℓ (qj hd hδ u z (S^[j] nw))
    have hβ_bd : ∀ j, ‖βs j‖ ≤ C_β * |θ| * γ1 ^ j := fun j => by
      have hj := jy j hnw.1 hnw.2.1
      refine ((hℓ_norm (ja hz1 hj.1).1).trans (ja hz1 hj.1).2.1).trans ?_
      calc K * pf (S^[j] nw) ≤ K * (jb2 * γ1 ^ j * (C_w * |θ|)) :=
            mul_le_mul_of_nonneg_left ((jbp j hnw.1 hnw.2.1).trans
              (mul_le_mul_of_nonneg_left (hnw.2.2.trans jg6) (by positivity))) (le_of_lt hK)
        _ = C_β * |θ| * γ1 ^ j := by dsimp [C_β]; ring
    have ke : 0 < ‖ev‖ := lt_of_lt_of_le (by positivity) jir
    let jm : ℕ → ℂ := fun n => ev ^ n * (1 + ∑ j ∈ range n, βs j / ev ^ (j + 1))
    have jco : ∀ n, (qj hd hδ u z)^[n] (fun _ _ => 1) = fun y v => jm n * g y v + S^[n] nw y v := by
      intro n; induction n with
      | zero => funext y v; simp [jm, g, nw]
      | succ n ih =>
        rw [iterate_succ_apply', ih, (q0 hd hδ u z).1, (q0 hd hδ u z).2.2, kz]; funext y v
        have jhr : jm (n + 1) = ev * jm n + βs n := by
          have hne : ev ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ke)
          dsimp only [jm]
          rw [sum_range_succ, mul_add, mul_add,
            mul_div_cancel₀ _ (pow_ne_zero (n + 1) hne), pow_succ]
          ring
        rw [iterate_succ_apply', jhr]; dsimp only [S, βs]; ring
    have kx : γ1 / ‖ev‖ < 1 := (div_lt_one ke).mpr (by linarith)
    have ja2 : ρ_gap / ‖ev‖ ≤ 1 - γ1 / ‖ev‖ := by
      rw [one_sub_div (ne_of_gt ke)]; exact div_le_div_of_nonneg_right (by linarith) (le_of_lt ke)
    have Kv : ∀ j, ‖βs j / ev ^ (j + 1)‖ ≤ (C_β * |θ| / ‖ev‖) * (γ1 / ‖ev‖) ^ j := fun j => by
        rw [norm_div, norm_pow, pow_succ]
        calc ‖βs j‖ / (‖ev‖ ^ j * ‖ev‖)
            ≤ (C_β * |θ| * γ1 ^ j) / (‖ev‖ ^ j * ‖ev‖) :=
              div_le_div_of_nonneg_right (hβ_bd j) (by positivity)
          _ = (C_β * |θ| / ‖ev‖) * (γ1 / ‖ev‖) ^ j := by
              rw [div_pow, div_mul_div_comm, mul_comm (‖ev‖ ^ j) ‖ev‖]
    have jaz : Summable fun j => ‖βs j / ev ^ (j + 1)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) Kv
        ((summable_geometric_of_lt_one (by positivity) kx).mul_left _)
    let α0 : ℂ := ∑' j, βs j / ev ^ (j + 1)
    have hα0_bd : ‖α0‖ ≤ C_α0 * |θ| := by
      calc ‖α0‖ ≤ ∑' j, (C_β * |θ| / ‖ev‖) * (γ1 / ‖ev‖) ^ j :=
            (norm_tsum_le_tsum_norm jaz).trans (jaz.tsum_le_tsum Kv
              ((summable_geometric_of_lt_one (by positivity) kx).mul_left _))
        _ = (C_β * |θ| / ‖ev‖) / (1 - γ1 / ‖ev‖) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) kx, ← div_eq_mul_inv]
        _ ≤ (C_β * |θ| / ‖ev‖) / (ρ_gap / ‖ev‖) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) ja2
        _ = (C_β / ρ_gap) * |θ| := by have : ‖ev‖ ≠ 0 := ne_of_gt ke; field_simp
        _ ≤ C_α0 * |θ| := by
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg θ)
            dsimp [C_α0]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_of_le_one_left (le_of_lt hρ_gap) (by dsimp [ρ_gap]; linarith))
    let w0 := w pb (pr hd); have hw0 : ‖w0‖ ≤ C_w * |θ| := (pz hw _ _).trans ((qh _).trans jg6)
    let α : ℂ := α0 + w0 + α0 * w0
    have hα_lin : ‖α‖ ≤ C_α * |θ| := by
      have h1 : ‖α0 * w0‖ ≤ C_α0 * C_w * |θ| := by
        rw [norm_mul]
        calc ‖α0‖ * ‖w0‖ ≤ (C_α0 * |θ|) * (C_w * 1) :=
              mul_le_mul hα0_bd (hw0.trans (mul_le_mul_of_nonneg_left
                (by simpa [k8] using hz1) (by positivity))) (norm_nonneg _) (by positivity)
          _ = C_α0 * C_w * |θ| := by ring
      refine (norm_add₃_le.trans (add_le_add (add_le_add hα0_bd hw0) h1)).trans ?_
      have : (C_α0 + C_w + C_α0 * C_w) * |θ| ≤ C_α * |θ| :=
        mul_le_mul_of_nonneg_right (by dsimp only [C_α]; linarith) (abs_nonneg θ)
      linarith
    have hα_q : ‖α‖ ≤ 1 / 4 := hα_lin.trans (by
      calc C_α * |θ| ≤ C_α * (1 / (4 * C_α)) :=
            mul_le_mul_of_nonneg_left (hθ.trans hθ0_α) (le_of_lt hCα_pos)
        _ = 1 / 4 := by have : C_α ≠ 0 := ne_of_gt hCα_pos; field_simp)
    refine ⟨ev, α, jec, jle, le_min hα_q hα_lin, fun n => ?_⟩
    rw [jco n]; have hsp := jaz.of_norm.sum_add_tsum_nat_add n
    have kf : jm n * g pb (pr hd) + S^[n] nw pb (pr hd) - ev ^ n * (1 + α) =
        -(ev ^ n * (∑' k, βs (k + n) / ev ^ (k + n + 1)) * g pb (pr hd)) + S^[n] nw pb (pr hd) := by
      dsimp only [jm, g, α, α0, w0]; rw [← hsp]; ring
    have jgv : ‖ev ^ n * ∑' k, βs (k + n) / ev ^ (k + n + 1)‖ ≤ C_α0 * γ1 ^ n := by
      have hsN := jaz.comp_injective (add_left_injective n); rw [norm_mul, norm_pow]
      calc ‖ev‖ ^ n * ‖∑' k, βs (k + n) / ev ^ (k + n + 1)‖
          ≤ ‖ev‖ ^ n * ∑' k, ((C_β * |θ| / ‖ev‖) * (γ1 / ‖ev‖) ^ n) * (γ1 / ‖ev‖) ^ k :=
            mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hsN).trans
              (hsN.tsum_le_tsum (fun k => (Kv (k + n)).trans (le_of_eq (by rw [pow_add]; ring)))
                ((summable_geometric_of_lt_one (by positivity) kx).mul_left _)))
              (by positivity)
        _ = γ1 ^ n * ((C_β * |θ| / ‖ev‖) / (1 - γ1 / ‖ev‖)) := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) kx, div_pow,
              div_eq_mul_inv]
            have : ‖ev‖ ^ n ≠ 0 := pow_ne_zero n (ne_of_gt ke)
            field_simp
        _ ≤ γ1 ^ n * ((C_β * 1 / ‖ev‖) / (ρ_gap / ‖ev‖)) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity)
              (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
                (by simpa [k8] using hz1) (by positivity)) (le_of_lt ke))
              (by positivity) ja2) (by positivity)
        _ = (C_β / ρ_gap) * γ1 ^ n := by have : ‖ev‖ ≠ 0 := ne_of_gt ke; field_simp
        _ ≤ C_α0 * γ1 ^ n := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_of_le_one_left (le_of_lt hρ_gap) (by dsimp [ρ_gap]; linarith)))
            (by positivity)
    have hg0 : ‖g pb (pr hd)‖ ≤ 2 := (pz hg _ _).trans ((qh _).trans hgn)
    have hSn : ‖S^[n] nw pb (pr hd)‖ ≤ 2 * jb2 * γ1 ^ n := (pz (jy n hnw.1 hnw.2.1).1 _ _).trans
        ((qh _).trans ((jbp n hnw.1 hnw.2.1).trans (by
          have : pf nw ≤ 2 := (hnw.2.2.trans jey).trans (by norm_num)
          have := mul_le_mul_of_nonneg_left this (show 0 ≤ jb2 * γ1 ^ n by positivity)
          linarith)))
    rw [kf]; refine (norm_add_le _ _).trans ?_
    rw [norm_neg, norm_mul]; have := mul_le_mul jgv hg0 (norm_nonneg _) (by positivity)
    linarith
  let jh : ℝ → ℂ := fun θ => if h : |θ| ≤ θ0 then Classical.choose (hfor_θ θ h) else 0
  let αF : ℝ → ℂ := fun θ =>
    if h : |θ| ≤ θ0 then Classical.choose (Classical.choose_spec (hfor_θ θ h)) else 0
  refine ⟨θ0, σ2, C_α, 2 * jb2 + 2 * C_α0, γ1, jh, αF, hθ0_pos, hθ0_min1, hσ2_pos,
    hCα_pos, add_pos (mul_pos (by norm_num) jbs) (mul_pos (by norm_num) hCα0_pos),
    hγ1_pos, hγ1_lt, fun θ hθ => ?_⟩
  simpa only [jh, αF, dif_pos hθ] using
    Classical.choose_spec (Classical.choose_spec (hfor_θ θ hθ))

private def wh : ∀ (y : qf) {n : ℕ}, p9 y n → qf
  | y, 0, _ => y
  | _, _ + 1, ⟨x, rest⟩ => wh x.1 rest

private noncomputable def zd {d : ℕ} {hd : 3 ≤ d} :
    ∀ (y : qf) {n : ℕ} (w : p9 y n), z5 d hd y → z5 d hd (wh y w)
  | _, 0, _, v => v
  | y, _ + 1, ⟨x, rest⟩, v => zd x.1 rest (pq x.1 y x.2 v)

private noncomputable def w7 {d : ℕ} {hd : 3 ≤ d} {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    ∀ (y : qf) {n : ℕ}, p9 y n → z5 d hd y → ℝ
  | _, 0, _, _ => 1
  | y, _ + 1, ⟨x, rest⟩, v =>
    py hd hδ u x.1 y x.2 v * w7 hδ u x.1 rest (pq x.1 y x.2 v)

private theorem Pb {d : ℕ} {hd : 3 ≤ d} {δ : ℝ} (hδ : 0 < δ) (u : ℝ) (θ : ℝ) (f : qa d hd) :
    ∀ (n : ℕ) (y : qf) (v : z5 d hd y), (qj hd hδ u (I * (θ : ℂ)))^[n] f y v = ∑ w : p9 y n,
          (w7 hδ u y w v : ℂ) * Complex.exp (I * (θ : ℂ) * (pu (ph w) : ℂ)) * f (wh y w) (zd y w v)
  | 0, y, v => by
    change f y v = ∑ w : PUnit, (w7 hδ u y (show p9 y 0 from w) v : ℂ) *
      Complex.exp (I * (θ : ℂ) * (pu (ph (show p9 y 0 from w)) : ℂ)) *
      f (wh y (show p9 y 0 from w)) (zd y (show p9 y 0 from w) v)
    simp [w7, ph, pu, wh, zd]
  | n + 1, y, v => by
    rw [iterate_succ_apply']
    let F : (Σ x : {x : qf // x ≠ pk y}, p9 x.1 n) → ℂ := fun p => let pw : p9 y (n + 1) := p
      (w7 hδ u y pw v : ℂ) * Complex.exp (I * (θ : ℂ) * (pu (ph pw) : ℂ)) * f (wh y pw) (zd y pw v)
    have jo : ∑ x : {x : qf // x ≠ pk y}, (py hd hδ u x.1 y x.2 v : ℂ) *
          Complex.exp (I * (θ : ℂ) * (pg x.1 : ℂ)) *
          (qj hd hδ u (I * (θ : ℂ)))^[n] f x.1 (pq x.1 y x.2 v) =
        ∑ x : {x : qf // x ≠ pk y}, ∑ rest : p9 x.1 n, F ⟨x, rest⟩ := by
      refine sum_congr rfl fun x _ => ?_
      rw [Pb hδ u θ f n x.1 (pq x.1 y x.2 v), mul_sum]; refine sum_congr rfl fun rest _ => ?_
      dsimp only [F, w7, ph, wh, zd]
      rw [wn, Int.cast_add, mul_add, Complex.exp_add, ofReal_mul]; ring
    exact jo.trans (Fintype.sum_sigma (f := F)).symm

private theorem Wd {d : ℕ} (hd : 3 ≤ d) {δ : ℝ} (hδ : 0 < δ) (u : ℝ)
    (jf : qe hd δ u = 1) {θ0 : ℝ} (hθ0 : 0 < θ0) (hθ0_pi : θ0 ≤ pi / 2) :
    ∃ (C2 γ2 : ℝ), 0 < C2 ∧ 0 < γ2 ∧ γ2 < 1 ∧ ∀ θ : ℝ, θ0 ≤ |θ| → |θ| ≤ pi / 2 → ∀ n : ℕ,
        ‖(qj hd hδ u (I * (θ : ℂ)))^[n] (fun _ _ => 1) pb (pr hd)‖ ≤ C2 * γ2 ^ n := by
  obtain ⟨hp0, hpL, Kb, kj, _⟩ := Pv hd hδ u jf
  let M₀ : ℝ := 6 * Pu d hd δ u; have Js : 0 < M₀ := by positivity
  let s0 : ℝ := Real.sin θ0
  have Jx : 0 < s0 := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith [pi_pos])
  have jgi : s0 ≤ 1 := Real.sin_le_one θ0
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℕ, M₀ * ((1 / 4 : ℝ) ^ K1 * (1 / (d : ℝ))) ≤ s0 / 4 := by
    have ht : Tendsto (fun k : ℕ => M₀ * ((1 / 4 : ℝ) ^ k * (1 / (d : ℝ))))
        atTop (nhds 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 4 : ℝ) < 1)).mul_const (1 / (d : ℝ))).const_mul M₀
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) (s0 / 4) (by positivity)
    refine ⟨N, le_of_lt ?_⟩
    have hh := hN N (le_refl N); rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hh
  let N : ℕ := K1 + 2; have jl1 : 1 ≤ N := by omega
  have jip : Qn hd δ u ≤ 1 := (kj pb pb (qk pb) (pr hd)).2 |> le_trans (kj pb pb (qk pb) (pr hd)).1
  let η : ℝ := (1 / 16 : ℝ) * Qn hd δ u ^ N * s0 ^ 2; have hη_pos : 0 < η := by positivity
  have hη_16 : η ≤ 1 / 16 := by
    have : Qn hd δ u ^ N * s0 ^ 2 ≤ 1 := mul_le_one₀ (pow_le_one₀ (le_of_lt hp0) jip) (sq_nonneg s0)
        (by nlinarith [Real.abs_sin_le_one θ0])
    dsimp [η]; linarith
  have hη_lt1 : η < 1 := by linarith
  have jev : ∀ (θ : ℝ) {f}, pl f → zc f ≤ 1 → wj f ≤ M₀ → pl (qj hd hδ u (I * (θ : ℂ)) f) ∧
      zc (qj hd hδ u (I * (θ : ℂ)) f) ≤ 1 ∧
      wj (qj hd hδ u (I * (θ : ℂ)) f) ≤ M₀ := fun θ {f} hf hs hm => by
    have h := wo hδ u jf (fun x => Complex.exp (I * (θ : ℂ) * (pg x : ℂ))) zero_le_one (fun x => by
        rw [show I * (θ : ℂ) * (pg x : ℂ) = ((θ * (pg x : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
          norm_exp_ofReal_mul_I]) hf
    exact ⟨h.1, (h.2.1.trans (by rw [one_mul])).trans hs,
      (h.2.2.1.trans (by rw [one_mul])).trans (by
        have := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * Pu d hd δ u by positivity)
        dsimp [M₀] at hm ⊢; linarith)⟩
  have jbo : ∀ k y (v : z5 d hd y), (∑ w : p9 y k, w7 hδ u y w v = 1) ∧
      (∀ w : p9 y k, Qn hd δ u ^ k ≤ w7 hδ u y w v) := by
    intro k; induction k with
    | zero => intro y v; exact ⟨by change (∑ _w : PUnit, (1 : ℝ)) = 1; simp,
        fun _ => by simp [w7]⟩
    | succ k ik =>
      intro y v; refine ⟨?_, fun ⟨x, rest⟩ => ?_⟩
      · let F : (Σ x : {x : qf // x ≠ pk y}, p9 x.1 k) → ℝ :=
          fun p => w7 hδ u y (show p9 y (k + 1) from p) v
        change (∑ p : (Σ x : {x : qf // x ≠ pk y}, p9 x.1 k), F p) = 1
        rw [Fintype.sum_sigma (f := F)]
        simp_rw [F, w7, ← mul_sum, (ik _ _).1, mul_one]; exact Kb y v
      · dsimp [w7]; rw [pow_succ']
        exact mul_le_mul (kj x.1 y x.2 v).1 ((ik x.1 _).2 rest) (by positivity)
          (le_trans (le_of_lt hp0) (kj x.1 y x.2 v).1)
  have jlb : ∀ θ : ℝ, θ0 ≤ |θ| → |θ| ≤ pi / 2 → ∀ {f}, pl f → zc f ≤ 1 → wj f ≤ M₀ →
      zc ((qj hd hδ u (I * (θ : ℂ)))^[N] f) ≤ 1 - η := by
    intro θ hθ1 hθ2 f hf hfs hfm
    have jor : s0 ≤ |Real.sin θ| := by
      have : |Real.sin θ| = Real.sin |θ| := by
        rcases le_total 0 θ with h | h
        · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h
            (by rw [abs_of_nonneg h] at hθ2; linarith))]
        · have jf5 : θ < 0 := lt_of_le_of_ne h fun h0 => by simp [h0] at hθ1; linarith
          have hsn : 0 ≤ Real.sin (-θ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
            (by rw [abs_of_nonpos h] at hθ2; linarith)
          rw [abs_of_neg jf5, ← abs_neg (Real.sin θ), ← Real.sin_neg, abs_of_nonneg hsn]
      rw [this]; exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hθ2 hθ1
    refine Px (by linarith) fun y v => ?_
    rw [Pb]; let z : qf := (y.1, true)
    let tail : ∀ k : ℕ, p9 z k := fun k => Nat.rec PUnit.unit (fun _ ih => ⟨⟨z, qk z⟩, ih⟩) k
    have jlk : ∀ k, wh z (tail k) = z := fun k => by
      induction k with | zero => rfl | succ k ik => exact ik
    have jah : ∀ k, pu (ph (tail k)) = (k : ℤ) := fun k => by
      induction k with
      | zero => rfl
      | succ k ik =>
        change pu (z :: ph (tail k)) = _; rw [wn, ik]; simp [z, pg]; omega
    have jch : ∀ k (p q : z5 d hd z), ‖f (wh z (tail k)) (zd z (tail k) p) -
          f (wh z (tail k)) (zd z (tail k) q)‖ ≤
          M₀ * ((1 / 4 : ℝ) ^ k * po p q) := by
      intro k; induction k with
      | zero =>
        intro p q; simp only [tail, wh, zd, pow_zero, one_mul]
        exact (wb hf z p q).trans (mul_le_mul_of_nonneg_right hfm (p6 p q))
      | succ k ik =>
        intro p q
        exact (ik _ _).trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (zz (qk z) p q)
            (by positivity)).trans (le_of_eq (by rw [pow_succ']; ring))) (le_of_lt Js))
    have jbr : ∀ b : Bool, (!y.1, b) ≠ pk y := fun b heq => by
      have h1 := congrArg Prod.fst heq; rcases y with ⟨a, _⟩; cases a <;> simp [pk] at h1
    have jij : ∀ b : Bool, z ≠ pk (!y.1, b) := fun b heq => by
      have h1 := congrArg Prod.fst heq; rcases y with ⟨a, _⟩; cases a <;> simp [z, pk] at h1
    let w1 : p9 y N := ⟨⟨(!y.1, true), jbr true⟩, ⟨⟨z, jij true⟩, tail K1⟩⟩
    let w2 : p9 y N := ⟨⟨(!y.1, false), jbr false⟩, ⟨⟨z, jij false⟩, tail K1⟩⟩
    have joe : w1 ≠ w2 := fun h => by
      have := congrArg (fun w : p9 y N => w.1.1.2) h; simp [w1, w2] at this
    let P := fun w : p9 y N => w7 hδ u y w v
    let U := fun w : p9 y N => Complex.exp (I * (θ : ℂ) * (pu (ph w) : ℂ)) * f (wh y w) (zd y w v)
    obtain ⟨hPsum, jdc⟩ := jbo N y v
    have hP0 : ∀ w, 0 ≤ P w := fun w => le_trans (by positivity) (jdc w)
    have hU1 : ∀ w, ‖U w‖ ≤ 1 := fun w => by
      dsimp only [U]; rw [norm_mul, show I * (θ : ℂ) * (pu (ph w) : ℂ) =
        ((θ * (pu (ph w) : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I, one_mul]
      exact (pz hf _ _).trans hfs
    have jmw : ‖(P w1 : ℂ) * U w1 + (P w2 : ℂ) * U w2‖ ≤ P w1 + P w2 - η := by
      let fv1 := f (wh y w1) (zd y w1 v); let fv2 := f (wh y w2) (zd y w2 v)
      by_cases kh : ‖fv1‖ ≤ 1 / 2
      · have hu1 : ‖U w1‖ ≤ 1 / 2 := by
          dsimp only [U]; rw [norm_mul, show I * (θ : ℂ) * (pu (ph w1) : ℂ) =
            ((θ * (pu (ph w1) : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
            norm_exp_ofReal_mul_I, one_mul]; exact kh
        have h1 : ‖(P w1 : ℂ) * U w1‖ ≤ P w1 * (1 / 2) := by
          rw [norm_mul, norm_real, norm_of_nonneg (hP0 w1)]
          exact mul_le_mul_of_nonneg_left hu1 (hP0 w1)
        have h2 : ‖(P w2 : ℂ) * U w2‖ ≤ P w2 := by
          rw [norm_mul, norm_real, norm_of_nonneg (hP0 w2)]
          exact mul_le_of_le_one_right (hP0 w2) (hU1 w2)
        have hη_le : η ≤ (1 / 2 : ℝ) * P w1 := by
          have hs2 : s0 ^ 2 ≤ 1 := by nlinarith [Jx, jgi]
          calc η ≤ (1 / 16 : ℝ) * Qn hd δ u ^ N * 1 := mul_le_mul_of_nonneg_left hs2 (by positivity)
            _ ≤ (1 / 2 : ℝ) * Qn hd δ u ^ N := by linarith [show 0 < Qn hd δ u ^ N by positivity]
            _ ≤ (1 / 2 : ℝ) * P w1 := mul_le_mul_of_nonneg_left (jdc w1) (by norm_num)
        exact (norm_add_le _ _).trans (by linarith)
      · push Not at kh
        have jlz : ‖fv1 - fv2‖ ≤ s0 / 4 := (jch K1 _ _).trans ((mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (za _ _) (by positivity))
            (le_of_lt Js)).trans hK1)
        have jj9 : ‖Complex.exp (I * (θ : ℂ) * (pu (ph w1) : ℂ)) -
            Complex.exp (I * (θ : ℂ) * (pu (ph w2) : ℂ))‖ =
            2 * |Real.sin θ| := by
          have hc1 : pu (ph w1) = (K1 : ℤ) + 2 := by
            change pu ((!y.1, true) :: z :: ph (tail K1)) = _; rw [wn, wn, jah]; simp [z, pg]; omega
          have hc2 : pu (ph w2) = (K1 : ℤ) := by
            change pu ((!y.1, false) :: z :: ph (tail K1)) = _; rw [wn, wn, jah]; simp [z, pg]
          rw [hc1, hc2]
          have ki : Complex.exp (I * (θ : ℂ) * (((K1 : ℤ) + 2 : ℤ) : ℂ)) -
              Complex.exp (I * (θ : ℂ) * ((K1 : ℤ) : ℂ)) =
              Complex.exp ((((K1 : ℝ) + 1) * θ : ℝ) * I) *
                (Complex.exp ((θ : ℂ) * I) - Complex.exp (-(θ : ℂ) * I)) := by
            simp only [mul_sub, ← Complex.exp_add]; congr 1 <;> (congr 1; push_cast; ring)
          have jgw : Complex.exp ((θ : ℂ) * I) -
              Complex.exp (-(θ : ℂ) * I) = 2 * (Real.sin θ : ℂ) * I := by
            rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
              ← Complex.ofReal_sin]; ring
          rw [ki, norm_mul, norm_exp_ofReal_mul_I, one_mul, jgw,
            norm_mul, norm_mul, Complex.norm_ofNat, norm_real, Real.norm_eq_abs,
            norm_I, mul_one]
        have jix : (3 / 4 : ℝ) * s0 ≤ ‖U w1 - U w2‖ := by
          let e1 := Complex.exp (I * (θ : ℂ) * (pu (ph w1) : ℂ))
          let e2 := Complex.exp (I * (θ : ℂ) * (pu (ph w2) : ℂ))
          have he2 : ‖e2‖ = 1 := by
            dsimp only [e2]; rw [show I * (θ : ℂ) * (pu (ph w2) : ℂ) =
              ((θ * (pu (ph w2) : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
              norm_exp_ofReal_mul_I]
          have hsp : (e1 - e2) * fv1 = (U w1 - U w2) - e2 * (fv1 - fv2) := by
            dsimp [U, e1, e2, fv1, fv2]; ring
          have jdj := (congrArg norm hsp).le.trans (norm_sub_le _ _)
          rw [norm_mul, jj9, norm_mul, he2, one_mul] at jdj
          have : s0 ≤ 2 * |Real.sin θ| * ‖fv1‖ := by
            calc s0 = (2 * s0) * (1 / 2) := by ring
              _ ≤ (2 * |Real.sin θ|) * ‖fv1‖ :=
                mul_le_mul (by linarith) (le_of_lt kh) (by norm_num) (by positivity)
          linarith
        have jno : ‖U w1 + U w2‖ ≤ 2 - ‖U w1 - U w2‖ ^ 2 / 4 := by
          have hp_id : ‖U w1 + U w2‖ ^ 2 + ‖U w1 - U w2‖ ^ 2 = 2 * (‖U w1‖ ^ 2 + ‖U w2‖ ^ 2) := by
            simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
              Complex.sub_re, Complex.sub_im]; ring
          have h4 : ‖U w1 + U w2‖ ^ 2 ≤ 4 - ‖U w1 - U w2‖ ^ 2 := by
            have : ‖U w1‖ ^ 2 ≤ 1 := by nlinarith [hU1 w1, norm_nonneg (U w1)]
            have : ‖U w2‖ ^ 2 ≤ 1 := by nlinarith [hU1 w2, norm_nonneg (U w2)]
            linarith
          have jp8 : ‖U w1 - U w2‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hU1 w1, hU1 w2])
          have jhk : 0 ≤ 2 - ‖U w1 - U w2‖ ^ 2 / 4 := by nlinarith [norm_nonneg (U w1 - U w2)]
          have jcn : ‖U w1 + U w2‖ ^ 2 ≤ (2 - ‖U w1 - U w2‖ ^ 2 / 4) ^ 2 := by
            linarith [sq_nonneg (‖U w1 - U w2‖ ^ 2)]
          rw [← sqrt_sq (norm_nonneg _), ← sqrt_sq jhk]; exact sqrt_le_sqrt jcn
        let p := Qn hd δ u ^ N
        have jap : (P w1 : ℂ) * U w1 + (P w2 : ℂ) * U w2 =
            (p : ℂ) * (U w1 + U w2) + ((P w1 - p : ℝ) : ℂ) * U w1 +
              ((P w2 - p : ℝ) : ℂ) * U w2 := by push_cast; ring
        rw [jap]
        have b1 : ‖(p : ℂ) * (U w1 + U w2)‖ ≤ p * (2 - ‖U w1 - U w2‖ ^ 2 / 4) := by
          rw [norm_mul, norm_real, norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left jno (by positivity)
        have b2 : ‖((P w1 - p : ℝ) : ℂ) * U w1‖ ≤ P w1 - p := by
          rw [norm_mul, norm_real, norm_of_nonneg (sub_nonneg.mpr (jdc w1))]
          exact mul_le_of_le_one_right (sub_nonneg.mpr (jdc w1)) (hU1 w1)
        have b3 : ‖((P w2 - p : ℝ) : ℂ) * U w2‖ ≤ P w2 - p := by
          rw [norm_mul, norm_real, norm_of_nonneg (sub_nonneg.mpr (jdc w2))]
          exact mul_le_of_le_one_right (sub_nonneg.mpr (jdc w2)) (hU1 w2)
        have hη_le : η ≤ p * (‖U w1 - U w2‖ ^ 2 / 4) := by
          have h916 : (9 / 16 : ℝ) * s0 ^ 2 ≤ ‖U w1 - U w2‖ ^ 2 := by
            calc (9 / 16 : ℝ) * s0 ^ 2 = ((3 / 4 : ℝ) * s0) ^ 2 := by ring
              _ ≤ ‖U w1 - U w2‖ ^ 2 := pow_le_pow_left₀ (by positivity) jix 2
          have h116 : (1 / 16 : ℝ) * s0 ^ 2 ≤ ‖U w1 - U w2‖ ^ 2 / 4 := by linarith [sq_nonneg s0]
          calc η = p * ((1 / 16 : ℝ) * s0 ^ 2) := by dsimp [η, p]; ring
            _ ≤ p * (‖U w1 - U w2‖ ^ 2 / 4) := mul_le_mul_of_nonneg_left h116 (by positivity)
        have t1 := norm_add_le ((p : ℂ) * (U w1 + U w2) + ((P w1 - p : ℝ) : ℂ) * U w1)
          (((P w2 - p : ℝ) : ℂ) * U w2)
        have t2 := norm_add_le ((p : ℂ) * (U w1 + U w2)) (((P w1 - p : ℝ) : ℂ) * U w1)
        linarith [t1, t2, b1, b2, b3, hη_le]
    let _ : DecidableEq (p9 y N) := Classical.decEq _; let pair : Finset (p9 y N) := {w1, w2}
    have jf8 := (Finset.sum_add_sum_compl pair fun w => (P w : ℂ) * U w).symm
    have jfo := (Finset.sum_add_sum_compl pair P).symm
    have jau : (∑ w : p9 y N, (w7 hδ u y w v : ℂ) * Complex.exp (I * (θ : ℂ) * (pu (ph w) : ℂ)) *
        f (wh y w) (zd y w v)) =
        ∑ w : p9 y N, (P w : ℂ) * U w := sum_congr rfl fun _ _ => mul_assoc _ _ _
    rw [jau]; rw [jf8, Finset.sum_pair joe]
    have jp7 : ‖∑ w ∈ pairᶜ, (P w : ℂ) * U w‖ ≤ ∑ w ∈ pairᶜ, P w :=
      (norm_sum_le _ _).trans (sum_le_sum fun w _ => by
        rw [norm_mul, norm_real, norm_of_nonneg (hP0 w)]
        exact mul_le_of_le_one_right (hP0 w) (hU1 w))
    rw [Finset.sum_pair joe] at jfo; exact (norm_add_le _ _).trans (by linarith)
  let γ2 : ℝ := (1 - η) ^ ((1 : ℝ) / (N : ℝ))
  have hγ2_pos : 0 < γ2 := rpow_pos_of_pos (by linarith) _
  have hγ2_lt : γ2 < 1 := Real.rpow_lt_one (by linarith) (by linarith) (by positivity)
  have hγ2_pow : γ2 ^ N = 1 - η := by
    dsimp [γ2]; rw [← rpow_natCast, ← rpow_mul (by linarith),
      one_div_mul_cancel (by positivity), rpow_one]
  refine ⟨(1 - η)⁻¹, γ2, inv_pos.mpr (by linarith), hγ2_pos, hγ2_lt,
    fun θ hθ1 hθ2 n => ?_⟩
  let T := qj hd hδ u (I * (θ : ℂ))
  have ja9 : ∀ k {f}, pl f → zc f ≤ 1 → wj f ≤ M₀ →
      pl (T^[k] f) ∧ zc (T^[k] f) ≤ 1 ∧ wj (T^[k] f) ≤ M₀ := by
    intro k; induction k with
    | zero => intro f hf hs hm; exact ⟨hf, hs, hm⟩
    | succ k ik =>
      intro f hf hs hm; rw [iterate_succ_apply']
      obtain ⟨h1, h2, h3⟩ := ik hf hs hm; exact jev θ h1 h2 h3
  have jh3 : ∀ k (c : ℝ) (f : qa d hd),
      T^[k] (fun y v => (c : ℂ) * f y v) = fun y v => (c : ℂ) * T^[k] f y v := by
    intro k c; induction k with
    | zero => intro _; rfl
    | succ k ik =>
      intro f; rw [iterate_succ_apply', iterate_succ_apply', ik]
      exact (q0 hd hδ u (I * (θ : ℂ))).2.2 _ _
  have hq : ∀ q : ℕ, pl (T^[q * N] (fun _ _ => 1)) ∧ zc (T^[q * N] (fun _ _ => 1)) ≤ (1 - η) ^ q ∧
      wj (T^[q * N] (fun _ _ => 1)) ≤ (1 - η) ^ q * M₀ := by
    intro q; induction q with
    | zero =>
      simp only [zero_mul, iterate_zero_apply, pow_zero, one_mul]
      exact ⟨pd 1, Px zero_le_one fun _ _ => by simp,
        Pl (le_of_lt Js) fun _ _ _ => by
          rw [sub_self, norm_zero]; exact mul_nonneg (le_of_lt Js) (p6 _ _)⟩
    | succ q iq =>
      let c : ℝ := ((1 - η) ^ q)⁻¹; have jp : 0 < c := inv_pos.mpr (pow_pos (by linarith) q)
      let fq : qa d hd := fun y v => (c : ℂ) * T^[q * N] (fun _ _ => 1) y v
      have jay : pl fq := (pp (c : ℂ) iq.1).1
      have jb0 : zc fq ≤ 1 := Px zero_le_one fun y v => by
        dsimp [fq]; rw [norm_mul, norm_real, norm_of_nonneg (le_of_lt jp)]
        exact (mul_le_mul_of_nonneg_left ((pz iq.1 y v).trans iq.2.1)
          (le_of_lt jp)).trans (le_of_eq (inv_mul_cancel₀ (by positivity)))
      have Ky : wj fq ≤ M₀ := Pl (le_of_lt Js) fun y v w => by
        dsimp [fq]; rw [← mul_sub, norm_mul, norm_real, norm_of_nonneg (le_of_lt jp)]
        calc c * ‖T^[q * N] (fun _ _ => 1) y v - T^[q * N] (fun _ _ => 1) y w‖
            ≤ c * (((1 - η) ^ q * M₀) * po v w) := mul_le_mul_of_nonneg_left ((wb iq.1 y v w).trans
                (mul_le_mul_of_nonneg_right iq.2.2 (p6 v w))) (le_of_lt jp)
          _ = M₀ * po v w := by
              rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      have jkt : T^[(q + 1) * N] (fun _ _ => 1) =
          fun y v => (((1 - η) ^ q : ℝ) : ℂ) * T^[N] fq y v := by
        rw [show (q + 1) * N = N + q * N by ring, iterate_add_apply]
        dsimp [fq]; rw [jh3]; funext y v
        rw [← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ (by positivity),
          Complex.ofReal_one, one_mul]
      have jcb := ja9 N jay jb0 Ky; have jiu := jlb θ hθ1 hθ2 jay jb0 Ky; rw [jkt]
      refine ⟨(pp _ jcb.1).1, Px (by positivity) fun y v => ?_,
        Pl (by positivity) fun y v w => ?_⟩
      · rw [norm_mul, norm_real, norm_of_nonneg (by positivity), pow_succ]
        exact mul_le_mul_of_nonneg_left ((pz jcb.1 y v).trans jiu) (by positivity)
      · rw [← mul_sub, norm_mul, norm_real, norm_of_nonneg (by positivity), pow_succ]
        calc (1 - η) ^ q * ‖T^[N] fq y v - T^[N] fq y w‖
            ≤ (1 - η) ^ q * (((11 / 12 : ℝ) * M₀) * po v w) := by
              have jbq : wj (T^[N] fq) ≤ (11 / 12 : ℝ) * M₀ := by
                have Ks := ja9 (N - 1) jay jb0 Ky
                have jd5 : T^[N] fq = T (T^[N - 1] fq) := by
                  conv_lhs => rw [show N = (N - 1) + 1 by omega, iterate_succ_apply']
                rw [jd5]
                have hg1 := wo hδ u jf (fun x => Complex.exp (I * (θ : ℂ) * (pg x : ℂ))) zero_le_one
                  (fun x => by
                    rw [show I * (θ : ℂ) * (pg x : ℂ) =
                      ((θ * (pg x : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
                      norm_exp_ofReal_mul_I]) Ks.1
                refine (hg1.2.2.1.trans (by rw [one_mul])).trans ?_
                have := mul_le_mul_of_nonneg_left Ks.2.1 (show 0 ≤ 4 * Pu d hd δ u by positivity)
                dsimp [M₀] at Ks ⊢; linarith [Ks.2.2]
              exact mul_le_mul_of_nonneg_left ((wb jcb.1 y v w).trans
                (mul_le_mul_of_nonneg_right jbq (p6 v w))) (by positivity)
          _ ≤ ((1 - η) ^ (q + 1) * M₀) * po v w := by
              rw [pow_succ, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (p6 v w)
              have : (11 / 12 : ℝ) ≤ 1 - η := by linarith [hη_16]
              calc (1 - η) ^ q * ((11 / 12 : ℝ) * M₀)
                  ≤ (1 - η) ^ q * ((1 - η) * M₀) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity))
                      (by positivity)
                _ = (1 - η) ^ q * (1 - η) * M₀ := by ring
  have jdr : n = (n / N) * N + n % N := (Nat.div_add_mod' n N).symm
  have jb9 : ∀ k {f}, pl f → pl (T^[k] f) ∧ zc (T^[k] f) ≤ zc f := by
    intro k; induction k with
    | zero => intro f hf; exact ⟨hf, le_rfl⟩
    | succ k ik =>
      intro f hf; rw [iterate_succ_apply']
      have h := wo hδ u jf (fun x => Complex.exp (I * (θ : ℂ) * (pg x : ℂ))) zero_le_one
        (fun x => by
          rw [show I * (θ : ℂ) * (pg x : ℂ) = ((θ * (pg x : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
            norm_exp_ofReal_mul_I]) (ik hf).1
      exact ⟨h.1, (h.2.1.trans (by rw [one_mul])).trans (ik hf).2⟩
  have ji5 : ‖T^[n] (fun _ _ => 1) pb (pr hd)‖ ≤ (1 - η) ^ (n / N) := by
    conv_lhs => rw [jdr, add_comm, iterate_add_apply]
    have jdd := jb9 (n % N) (hq (n / N)).1
    exact (pz jdd.1 _ _).trans (jdd.2.trans (hq (n / N)).2.1)
  refine ji5.trans ?_
  have jho : n % N ≤ N := le_of_lt (Nat.mod_lt n jl1)
  conv_lhs => rw [← hγ2_pow, ← pow_mul, mul_comm N]
  calc γ2 ^ ((n / N) * N) = (γ2 ^ (n % N))⁻¹ * γ2 ^ n := by
        have hne : γ2 ^ (n % N) ≠ 0 := by positivity
        have hr : γ2 ^ n = γ2 ^ ((n / N) * N) * γ2 ^ (n % N) := by conv_lhs => rw [jdr, pow_add]
        rw [hr, mul_comm (γ2 ^ ((n / N) * N)) (γ2 ^ (n % N)), inv_mul_cancel_left₀ hne]
    _ ≤ (γ2 ^ N)⁻¹ * γ2 ^ n := mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hγ2_pos N)
          (pow_le_pow_of_le_one (le_of_lt hγ2_pos) (le_of_lt hγ2_lt) jho))
        (by positivity)
    _ = (1 - η)⁻¹ * γ2 ^ n := by rw [hγ2_pow]

private theorem Wu (m : ℤ) (hm : Even m) :
    ∫ θ in (-pi / 2)..(pi / 2), (Complex.exp (I * (θ : ℂ) * (m : ℂ))).re =
      if m = 0 then pi else 0 := by
  have hcos : ∀ θ : ℝ, (Complex.exp (I * (θ : ℂ) * (m : ℂ))).re =
      Real.cos ((m : ℝ) * θ) := fun θ => by
    rw [show I * (θ : ℂ) * (m : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) * I by
      push_cast; ring, exp_ofReal_mul_I, Complex.add_re, ofReal_re,
      Complex.mul_re, ofReal_im, I_re, I_im]
    ring
  simp_rw [hcos]; by_cases hm0 : m = 0
  · subst hm0; simp; ring
  · rw [if_neg hm0]
    obtain ⟨l, rfl⟩ := hm
    have hl0 : l ≠ 0 := fun h => hm0 (by simp [h])
    have jn0 : ((l + l : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hm0
    let F : ℝ → ℝ := fun θ => Real.sin (((l + l : ℤ) : ℝ) * θ) / ((l + l : ℤ) : ℝ)
    have jb7 : ∀ θ ∈ Set.uIcc (-pi / 2) (pi / 2),
        HasDerivAt F (Real.cos (((l + l : ℤ) : ℝ) * θ)) θ := fun θ _ => by
      have h1 : HasDerivAt (fun θ : ℝ => ((l + l : ℤ) : ℝ) * θ) ((l + l : ℤ) : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul ((l + l : ℤ) : ℝ)
      exact ((h1.sin).div_const ((l + l : ℤ) : ℝ)).congr_deriv (mul_div_cancel_right₀ _ jn0)
    have Jk : IntervalIntegrable (fun θ => Real.cos (((l + l : ℤ) : ℝ) * θ))
        volume (-pi / 2) (pi / 2) :=
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [integral_eq_sub_of_hasDerivAt jb7 Jk]
    have h1 : ((l + l : ℤ) : ℝ) * (pi / 2) = (l : ℝ) * pi := by push_cast; ring
    have h2 : ((l + l : ℤ) : ℝ) * (-pi / 2) = ((-l : ℤ) : ℝ) * pi := by push_cast; ring
    dsimp only [F]; rw [h1, h2, Real.sin_int_mul_pi, Real.sin_int_mul_pi]; simp

private theorem Zo {g : ℝ → ℝ} (jh5 : Continuous g) (jh0 : ∀ θ, g (-θ) = g θ)
    {sk je c_g jb jz θ1 e₁ e₂ : ℝ}
    (hsk : 0 < sk) (ha : 0 < je) (hcg : 0 < c_g) (hA : je < jb)
    (hAm : 20 / (c_g * je) ≤ jb) (jid : 0 ≤ jz)
    (hθ1 : 0 < θ1) (hθ1_pi : θ1 ≤ pi / 2) (hAθ1 : jb / sk ≤ θ1)
    (_he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (jcf : 2 * jb * jz * (1 / sk) ≤ je / 4)
    (jk5 : 2 * θ1 * e₁ * sk ≤ je / 8)
    (jju : pi * e₂ * sk ≤ je / 8)
    (jo6 : ∀ θ, |θ| ≤ je / sk → (1 / 2 : ℝ) - e₁ ≤ g θ)
    (jjd : ∀ θ, |θ| ≤ jb / sk → -(jz / sk) - e₁ ≤ g θ)
    (jhz : ∀ θ, jb / sk ≤ |θ| → |θ| ≤ θ1 → -((5 / 4 : ℝ) / (c_g * sk ^ 2 * θ ^ 2)) - e₁ ≤ g θ)
    (jkq : ∀ θ, θ1 ≤ |θ| → |θ| ≤ pi / 2 → -e₂ ≤ g θ) :
    (je / 4) / sk ≤ ∫ θ in (-pi / 2)..(pi / 2), g θ := by
  have jl6 : 0 < jb := lt_trans ha hA; have jhs : 0 < je / sk := div_pos ha hsk
  have jlv : je / sk ≤ jb / sk := div_le_div_of_nonneg_right (le_of_lt hA) (le_of_lt hsk)
  have Kk : 0 < jb / sk := lt_of_lt_of_le jhs jlv
  have Jk : ∀ a b, IntervalIntegrable g volume a b := fun a b => jh5.intervalIntegrable a b
  have jl7 : ∀ {a b c : ℝ}, a ≤ b → (∀ θ ∈ Set.Icc a b, c ≤ g θ) →
      c * (b - a) ≤ ∫ θ in a..b, g θ := fun hab hle => by
    simpa [mul_comm] using
      integral_mono_on hab intervalIntegrable_const (Jk _ _) hle
  have K6 : ∀ {a b : ℝ}, ∫ θ in (-b)..(-a), g θ = ∫ θ in a..b, g θ := fun {a b} => by
    have hc := intervalIntegral.integral_comp_neg (f := g) (a := a) (b := b)
    simp_rw [jh0] at hc; exact hc.symm
  have jcc : IntervalIntegrable (fun θ : ℝ => (θ ^ 2)⁻¹) volume
      (jb / sk) θ1 := ContinuousOn.intervalIntegrable fun θ hθ =>
    ((continuousOn_id.pow 2).inv₀ fun x hx => by
      rw [Set.uIcc_of_le hAθ1] at hx
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le Kk hx.1))) θ hθ
  have hI_in : ((1 / 2 : ℝ) - e₁) * (2 * (je / sk)) ≤ ∫ θ in (-(je / sk))..(je / sk), g θ := by
    have := jl7 (by linarith) fun θ hθ => jo6 θ (abs_le.mpr hθ)
    linarith
  have hI_mR : (-(jz / sk) - e₁) * (jb / sk - je / sk) ≤ ∫ θ in (je / sk)..(jb / sk), g θ :=
    jl7 jlv fun θ hθ => jjd θ (abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩)
  have jhj : ∫ θ in (jb / sk)..θ1, (θ ^ 2)⁻¹ ≤ 1 / (jb / sk) := by
    have hd' : ∀ θ ∈ Set.uIcc (jb / sk) θ1,
        HasDerivAt (fun x : ℝ => -x⁻¹) (-(-(θ ^ 2)⁻¹)) θ := fun θ hθ => by
      rw [Set.uIcc_of_le hAθ1] at hθ; exact (hasDerivAt_inv (ne_of_gt (lt_of_lt_of_le Kk hθ.1))).neg
    simp only [neg_neg] at hd'; rw [integral_eq_sub_of_hasDerivAt hd' jcc, one_div]
    linarith [inv_nonneg.mpr (le_of_lt hθ1)]
  have jok : ((5 / 4 : ℝ) / (c_g * sk ^ 2)) * (1 / (jb / sk)) ≤ (je / 16) / sk := by
    have heq : ((5 / 4 : ℝ) / (c_g * sk ^ 2)) * (1 / (jb / sk)) =
        ((5 / 4 : ℝ) / (c_g * jb)) / sk := by field_simp
    rw [heq]; refine div_le_div_of_nonneg_right ?_ (le_of_lt hsk)
    exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hAm (le_of_lt hcg))).trans (le_of_eq (by field_simp; ring))
  have hI_tR : -((je / 16) / sk) - e₁ * (θ1 - jb / sk) ≤ ∫ θ in (jb / sk)..θ1, g θ := by
    let ψ : ℝ → ℝ := fun θ => -(((5 / 4 : ℝ) / (c_g * sk ^ 2)) * (θ ^ 2)⁻¹) - e₁
    have hψi : IntervalIntegrable ψ volume (jb / sk) θ1 :=
      (jcc.const_mul _).neg.sub intervalIntegrable_const
    have hm := integral_mono_on hAθ1 hψi (Jk _ _) fun θ hθ => by
      have hp := jhz θ (by rw [abs_of_pos (lt_of_lt_of_le Kk hθ.1)]; exact hθ.1)
        (by rw [abs_of_pos (lt_of_lt_of_le Kk hθ.1)]; exact hθ.2)
      dsimp only [ψ]
      rwa [show ((5 / 4 : ℝ) / (c_g * sk ^ 2)) * (θ ^ 2)⁻¹ =
        (5 / 4 : ℝ) / (c_g * sk ^ 2 * θ ^ 2) by ring]
    have hψv : ∫ θ in (jb / sk)..θ1, ψ θ =
        -(((5 / 4 : ℝ) / (c_g * sk ^ 2)) * ∫ θ in (jb / sk)..θ1, (θ ^ 2)⁻¹) -
        e₁ * (θ1 - jb / sk) := by
      have h1 : IntervalIntegrable (fun θ : ℝ =>
          -(((5 / 4 : ℝ) / (c_g * sk ^ 2)) * (θ ^ 2)⁻¹)) volume
          (jb / sk) θ1 := (jcc.const_mul _).neg
      have h2 : IntervalIntegrable (fun _ : ℝ => e₁) volume (jb / sk) θ1 := intervalIntegrable_const
      dsimp only [ψ]
      rw [integral_sub h1 h2, integral_neg, integral_const_mul, integral_const,
        smul_eq_mul, mul_comm (θ1 - _)]
    have hc1 := mul_le_mul_of_nonneg_left jhj (show 0 ≤ (5 / 4 : ℝ) / (c_g * sk ^ 2) by positivity)
    linarith
  have hI_oR : -e₂ * (pi / 2 - θ1) ≤ ∫ θ in θ1..(pi / 2), g θ := jl7 hθ1_pi fun θ hθ => jkq θ
      (by rw [abs_of_pos (lt_of_lt_of_le hθ1 hθ.1)]; exact hθ.1)
      (by rw [abs_of_pos (lt_of_lt_of_le hθ1 hθ.1)]; exact hθ.2)
  have jx : ∫ θ in (-pi / 2)..(pi / 2), g θ = (∫ θ in (-(je / sk))..(je / sk), g θ) +
      2 * (∫ θ in (je / sk)..(jb / sk), g θ) +
      2 * (∫ θ in (jb / sk)..θ1, g θ) +
      2 * (∫ θ in θ1..(pi / 2), g θ) := by
    have s1 := (integral_add_adjacent_intervals (Jk (-pi / 2) (-θ1)) (Jk (-θ1) (-(jb / sk)))).symm
    have s2 := (integral_add_adjacent_intervals
      (Jk (-pi / 2) (-(jb / sk))) (Jk (-(jb / sk)) (-(je / sk)))).symm
    have s3 := (integral_add_adjacent_intervals
      (Jk (-pi / 2) (-(je / sk))) (Jk (-(je / sk)) (je / sk))).symm
    have s4 := (integral_add_adjacent_intervals
      (Jk (-pi / 2) (je / sk)) (Jk (je / sk) (jb / sk))).symm
    have s5 := (integral_add_adjacent_intervals (Jk (-pi / 2) (jb / sk)) (Jk (jb / sk) θ1)).symm
    have s6 := (integral_add_adjacent_intervals (Jk (-pi / 2) θ1) (Jk θ1 (pi / 2))).symm
    have eA : ∫ θ in (-θ1)..(-(jb / sk)), g θ = ∫ θ in (jb / sk)..θ1, g θ := K6
    have eB : ∫ θ in (-(jb / sk))..(-(je / sk)), g θ = ∫ θ in (je / sk)..(jb / sk), g θ := K6
    have eC : ∫ θ in (-pi / 2)..(-θ1), g θ = ∫ θ in θ1..(pi / 2), g θ := by
      simpa [neg_div] using (K6 (a := θ1) (b := pi / 2))
    linarith
  have b_mid : 2 * ((jz / sk) * (jb / sk - je / sk)) ≤ (je / 4) / sk := by
    have h1 : 2 * ((jz / sk) * (jb / sk - je / sk)) ≤ (2 * jb * jz * (1 / sk)) / sk := by
      have := mul_le_mul_of_nonneg_left (show jb / sk - je / sk ≤ jb / sk by linarith)
        (div_nonneg jid (le_of_lt hsk))
      calc 2 * ((jz / sk) * (jb / sk - je / sk))
          ≤ 2 * ((jz / sk) * (jb / sk)) := by linarith
        _ = (2 * jb * jz * (1 / sk)) / sk := by ring
    exact h1.trans (div_le_div_of_nonneg_right jcf (le_of_lt hsk))
  have b_err : 2 * θ1 * e₁ ≤ (je / 8) / sk := (le_div_iff₀ hsk).mpr (by linarith)
  have b_out : 2 * (e₂ * (pi / 2 - θ1)) ≤ (je / 8) / sk :=
    (show 2 * (e₂ * (pi / 2 - θ1)) ≤ pi * e₂ by nlinarith).trans
      ((le_div_iff₀ hsk).mpr (by linarith))
  have jh6 : ((1 / 2 : ℝ) - e₁) * (2 * (je / sk)) + 2 * ((-(jz / sk) - e₁) * (jb / sk - je / sk)) +
      2 * (-((je / 16) / sk) - e₁ * (θ1 - jb / sk)) +
      2 * (-e₂ * (pi / 2 - θ1)) =
      je / sk - 2 * ((jz / sk) * (jb / sk - je / sk)) -
      2 * ((je / 16) / sk) - 2 * θ1 * e₁ - 2 * (e₂ * (pi / 2 - θ1)) := by ring
  have jq : je / sk - (je / 4) / sk - 2 * ((je / 16) / sk) -
      (je / 8) / sk - (je / 8) / sk = (3 / 8 : ℝ) * (je / sk) := by ring
  have h8 : (je / 4) / sk ≤ (3 / 8 : ℝ) * (je / sk) := by
    rw [show (je / 4) / sk = (1 / 4 : ℝ) * (je / sk) by ring]; linarith
  rw [jx]; linarith

private theorem Qe {d : ℕ} (hd : 3 ≤ d)
    {δ u : ℝ} (hδ : 0 < δ) (jf : qe hd δ u = 1)
    (jaw : ∀ u' : ℝ, 1 ≤ qe hd δ u')
    (j3 : ∀ (x y : qf), x ≠ pk y → ∀ v : z5 d hd y, 0 < q4 hd x y v + (u / δ) * (pg x : ℝ)) :
    poincareSeries (zj hd (u / δ) : Set (GLd d)) δ = ⊤ := by
  obtain ⟨θ0, σ2, C_α, C_err, γ1, jh, αF, hθ0, hθ0_min, hσ2, hC_α, jp9, hγ1_0, hγ1_1,
    jf4⟩ := Wt hd hδ u jf jaw
  have hθ0_1 : θ0 ≤ 1 := hθ0_min.trans (min_le_left _ _)
  have hθ0_pi : θ0 ≤ pi / 2 := hθ0_min.trans (min_le_right _ _)
  let θ1 : ℝ := min θ0 (1 / sqrt (2 * σ2)); have hθ1_pos : 0 < θ1 := lt_min hθ0 (by positivity)
  have hθ1_0 : θ1 ≤ θ0 := min_le_left _ _
  have hθ1_s : θ1 ≤ 1 / sqrt (2 * σ2) := min_le_right _ _
  clear_value θ1
  have hθ1_pi : θ1 ≤ pi / 2 := hθ1_0.trans hθ0_pi
  obtain ⟨C₂', γ₂', hC₂', hγ2'_0, hγ2'_1, haway'⟩ := Wd hd hδ u jf hθ1_pos hθ1_pi
  obtain ⟨F, Ja⟩ : ∃ F : ℕ → ℝ → ℝ, ∀ k θ, F k θ =
      ((qj hd hδ u (I * (θ : ℂ)))^[2 * k] (fun _ _ => 1) pb (pr hd)).re :=
    ⟨_, fun _ _ => rfl⟩
  have jd9 : ∀ k, Continuous (F k) := fun k => by
    have : F k = fun θ => ∑ w : p9 pb (2 * k), w7 hδ u pb w (pr hd) *
          Real.cos ((pu (ph w) : ℝ) * θ) := by
      funext θ; rw [Ja, Pb, re_sum]; refine sum_congr rfl fun w _ => ?_
      have he : I * (θ : ℂ) * (pu (ph w) : ℂ) =
          (((pu (ph w) : ℝ) * θ : ℝ) : ℂ) * I := by push_cast; ring
      rw [mul_one, he, exp_ofReal_mul_I, Complex.mul_re, ofReal_re,
        ofReal_im, zero_mul, sub_zero, Complex.add_re, Complex.mul_re, I_re,
        I_im, mul_zero, sub_eq_add_neg]
      simp only [ofReal_re, ofReal_im]; ring
    rw [this]
    exact continuous_finsetSum _ fun w _ =>
      continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  let H := p4 hd δ u; have jj : 0 < H := lt_of_lt_of_le zero_lt_one (qo hd hδ u)
  have jbm : ∀ n y (w : p9 y n) (v : z5 d hd y), w7 hδ u y w v = (qz hd hδ u y v)⁻¹ *
        exp (-δ * qs hd (ph w) y (ps w) v - u * (pu (ph w) : ℝ)) *
        qz hd hδ u (wh y w) (zd y w v) := by
    intro n; induction n with
    | zero =>
      intro y w v
      simp [w7, ph, qs, pu, wh, zd, inv_mul_cancel₀ (ne_of_gt ((p7 hd hδ u).2.1.1 y v))]
    | succ n ih =>
      intro y ⟨x, rest⟩ v; dsimp only [w7, py, wh, zd]; rw [ih x.1 rest (pq x.1 y x.2 v)]
      have jbr : qz hd hδ u x.1 (pq x.1 y x.2 v) ≠ 0 := ne_of_gt ((p7 hd hδ u).2.1.1 x.1 _)
      have kc : exp (-δ * q4 hd x.1 y v - u * (pg x.1 : ℝ)) *
          exp (-δ * qs hd (ph rest) x.1 (ps rest) (pq x.1 y x.2 v) - u * (pu (ph rest) : ℝ)) =
          let pw : p9 y (n + 1) := ⟨x, rest⟩
          exp (-δ * qs hd (ph pw) y (ps pw) v - u * (pu (ph pw) : ℝ)) := by
        rw [← exp_add]; congr 1
        change _ = -δ * (q4 hd x.1 y v + qs hd (ph rest) x.1 _ _) - u * (pu (x.1 :: ph rest) : ℝ)
        rw [wn, Int.cast_add]; ring
      rw [← kc]; field_simp
  have jbe : ∀ k : ℕ, ∫ θ in (-pi / 2)..(pi / 2), F k θ ≤
      pi * H * ∑ w ∈ (Finset.univ : Finset (p9 pb (2 * k))).filter (fun w => pu (ph w) = 0),
        exp (-δ * qs hd (ph w) pb (ps w) (pr hd)) := by
    intro k
    have jkp : ∀ θ, F k θ = ∑ w : p9 pb (2 * k), w7 hδ u pb w (pr hd) *
          (Complex.exp (I * (θ : ℂ) * (pu (ph w) : ℂ))).re := fun θ => by
      rw [Ja, Pb, re_sum]; exact sum_congr rfl fun w _ => by simp
    simp_rw [jkp]
    rw [intervalIntegral.integral_finsetSum fun w _ => by
      have hc : Continuous fun θ : ℝ => (Complex.exp (I * (θ : ℂ) * (pu (ph w) : ℂ))).re :=
        Complex.continuous_re.comp (Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
      exact (continuous_const.mul hc).intervalIntegrable _ _]
    have J4 : ∀ w : p9 pb (2 * k), ∫ θ in (-pi / 2)..(pi / 2), w7 hδ u pb w (pr hd) *
            (Complex.exp (I * (θ : ℂ) * (pu (ph w) : ℂ))).re =
        if pu (ph w) = 0 then
          pi * w7 hδ u pb w (pr hd) else 0 := fun w => by
      rw [integral_const_mul, Wu _ (Qi _ ⟨k, by rw [Po]; ring⟩)]; split_ifs <;> ring
    simp_rw [J4, ← Finset.sum_filter, mul_sum]; refine sum_le_sum fun w hw => ?_
    have joa : pu (ph w) = 0 := (Finset.mem_filter.mp hw).2
    rw [jbm, (p7 hd hδ u).2.2.1, inv_one, one_mul, joa, Int.cast_zero, mul_zero, sub_zero]
    have hlb := mul_le_mul_of_nonneg_left (qy hd hδ u (wh pb w) (zd pb w (pr hd))).2
      (mul_nonneg (le_of_lt pi_pos) (le_of_lt (exp_pos (-δ * qs hd (ph w) pb (ps w) (pr hd)))))
    linarith
  let je : ℝ := 1 / sqrt (10 * σ2 + 1); have j8 : 0 < je := by positivity
  let c_g : ℝ := (3 / 2 : ℝ) * σ2; have hc_g : 0 < c_g := by positivity
  let jb : ℝ := max (je + 1) (20 / (c_g * je))
  have jgd : je < jb := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hjb_r : 20 / (c_g * je) ≤ jb := le_max_right _ _
  clear_value jb
  have jl6 : 0 < jb := lt_trans j8 jgd; let jz : ℝ := 2 * C_α * jb ^ 3 + C_α * jb
  have jag : ∀ (n : ℕ) (z₁ z₂ : ℂ), ‖z₁‖ ≤ 1 → ‖z₂‖ ≤ 1 →
      ‖z₁ ^ n - z₂ ^ n‖ ≤ (n : ℝ) * ‖z₁ - z₂‖ := by
    intro n z₁ z₂ h1 h2; induction n with
    | zero => simp
    | succ n ih =>
      have hsp : z₁ ^ (n + 1) - z₂ ^ (n + 1) = z₁ ^ n * (z₁ - z₂) + (z₁ ^ n - z₂ ^ n) * z₂ := by
        simp [pow_succ]; ring
      rw [hsp]; push_cast; refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_pow]
      have b1 : ‖z₁‖ ^ n * ‖z₁ - z₂‖ ≤ 1 * ‖z₁ - z₂‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ (norm_nonneg _) h1) (norm_nonneg _)
      have b2 : ‖z₁ ^ n - z₂ ^ n‖ * ‖z₂‖ ≤ ((n : ℝ) * ‖z₁ - z₂‖) * 1 :=
        mul_le_mul ih h2 (norm_nonneg _) (by positivity)
      linarith
  have jcd : ∀ (n : ℕ) {x : ℝ}, 0 ≤ x → x ≤ 1 → 1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
    intro n x hx0 hx1; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]; push_cast
      calc 1 - ((n : ℝ) + 1) * x ≤ (1 - (n : ℝ) * x) * (1 - x) := by
            linarith [show 0 ≤ (n : ℝ) * x ^ 2 by positivity]
        _ ≤ (1 - x) ^ n * (1 - x) := mul_le_mul_of_nonneg_right ih (by linarith)
  have jaq : ∀ (k : ℕ), 1 ≤ k → jb / sqrt (k : ℝ) ≤ θ1 →
      (5 / 4 : ℝ) * σ2 * (jb / sqrt (k : ℝ)) ^ 2 ≤ 1 / 2 →
      (∀ θ, |θ| ≤ je / sqrt (k : ℝ) → (1 / 2 : ℝ) - C_err * γ1 ^ (2 * k) ≤ F k θ) ∧
      (∀ θ, |θ| ≤ jb / sqrt (k : ℝ) → -(jz / sqrt (k : ℝ)) - C_err * γ1 ^ (2 * k) ≤ F k θ) ∧
      (∀ θ, jb / sqrt (k : ℝ) ≤ |θ| → |θ| ≤ θ1 →
        -((5 / 4 : ℝ) / (c_g * (k : ℝ) * θ ^ 2)) - C_err * γ1 ^ (2 * k) ≤ F k θ) := by
    clear jd9 jbm jbe
    intro k hk hA_θ hA_half; have jd0 : 0 < sqrt (k : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hk)
    have jfs : sqrt (k : ℝ) ^ 2 = (k : ℝ) := sq_sqrt (Nat.cast_nonneg k)
    have Jo : ∀ θ, |θ| ≤ θ1 → ‖jh θ‖ ≤ 1 - (3 / 4 : ℝ) * σ2 * θ ^ 2 ∧
        1 - (5 / 4 : ℝ) * σ2 * θ ^ 2 ≤ (jh θ).re := fun θ hθ => by
      obtain ⟨hq, _, _, _⟩ := jf4 θ (hθ.trans hθ1_0)
      have h1mc : 0 ≤ 1 - σ2 * θ ^ 2 := by
        have h1 : θ ^ 2 ≤ 1 / (2 * σ2) := by
          rw [← sq_abs]
          exact (pow_le_pow_left₀ (abs_nonneg θ) (hθ.trans hθ1_s) 2).trans
            (by rw [one_div_pow, sq_sqrt (by positivity)])
        have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hσ2)
        have heq : σ2 * (1 / (2 * σ2)) = 1 / 2 := by field_simp
        rw [heq] at h2; linarith
      have hn1 : ‖jh θ‖ ≤ 1 - (3 / 4 : ℝ) * σ2 * θ ^ 2 := by
        have ht := norm_add_le (jh θ - (1 - ((σ2 * θ ^ 2 : ℝ) : ℂ))) (1 - ((σ2 * θ ^ 2 : ℝ) : ℂ))
        simp only [sub_add_cancel] at ht
        have h1n : ‖(1 : ℂ) - ((σ2 * θ ^ 2 : ℝ) : ℂ)‖ = 1 - σ2 * θ ^ 2 := by
          rw [show (1 : ℂ) - ((σ2 * θ ^ 2 : ℝ) : ℂ) = ((1 - σ2 * θ ^ 2 : ℝ) : ℂ) by
            push_cast; rfl, norm_real, Real.norm_eq_abs, abs_of_nonneg h1mc]
        linarith
      have hre : 1 - (5 / 4 : ℝ) * σ2 * θ ^ 2 ≤ (jh θ).re := by
        have := (abs_le.mp ((abs_re_le_norm _).trans hq)).1
        simp only [Complex.sub_re, Complex.one_re, ofReal_re] at this; linarith
      exact ⟨hn1, hre⟩
    refine ⟨fun θ hθ => ?_, fun θ hθ => ?_, fun θ hθ1 hθ2 => ?_⟩
    · have hθA : |θ| ≤ jb / sqrt (k : ℝ) :=
        hθ.trans (div_le_div_of_nonneg_right (le_of_lt jgd) (le_of_lt jd0))
      have hθ1 : |θ| ≤ θ1 := hθA.trans hA_θ; have hθ0 : |θ| ≤ θ0 := hθ1.trans hθ1_0
      obtain ⟨_, _, hα, jco⟩ := jf4 θ hθ0
      obtain ⟨hn1, hre⟩ := Jo θ hθ1
      have Ka : ‖jh θ‖ ≤ 1 := hn1.trans (by
        have : 0 ≤ (3 / 4 : ℝ) * σ2 * θ ^ 2 := by positivity
        linarith)
      have jio : σ2 * θ ^ 2 ≤ 1 / (10 * (k : ℝ)) := by
        have h1 : θ ^ 2 ≤ je ^ 2 / (k : ℝ) := by
          rw [← sq_abs, ← jfs, ← div_pow]; exact pow_le_pow_left₀ (abs_nonneg θ) hθ 2
        have ha2 : σ2 * je ^ 2 ≤ 1 / 10 := by
          dsimp [je]; rw [one_div_pow, sq_sqrt (by positivity),
            mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        calc σ2 * θ ^ 2 ≤ (σ2 * je ^ 2) / (k : ℝ) := by
              have := mul_le_mul_of_nonneg_left h1 (le_of_lt hσ2); rwa [← mul_div_assoc] at this
          _ ≤ (1 / 10 : ℝ) / (k : ℝ) := div_le_div_of_nonneg_right ha2 (Nat.cast_nonneg k)
          _ = 1 / (10 * (k : ℝ)) := by ring
      have jny : 1 - 1 / (8 * (k : ℝ)) ≤ (jh θ).re := by
        have h54 : (5 / 4 : ℝ) * σ2 * θ ^ 2 ≤ 1 / (8 * (k : ℝ)) := by
          calc (5 / 4 : ℝ) * σ2 * θ ^ 2 = (5 / 4) * (σ2 * θ ^ 2) := by ring
            _ ≤ (5 / 4) * (1 / (10 * (k : ℝ))) := mul_le_mul_of_nonneg_left jio (by norm_num)
            _ = 1 / (8 * (k : ℝ)) := by ring
        linarith
      have jjo : |(jh θ).re| ≤ 1 := (abs_re_le_norm _).trans Ka
      have jpf : (3 / 4 : ℝ) ≤ (jh θ).re ^ (2 * k) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hu1 : 1 / (8 * (k : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        have hb := jcd (2 * k) (x := 1 / (8 * (k : ℝ))) (by positivity) hu1
        have heq : 1 - ((2 * k : ℕ) : ℝ) * (1 / (8 * (k : ℝ))) = 3 / 4 := by
          have hk0 : (k : ℝ) ≠ 0 := by positivity
          push_cast; field_simp; norm_num
        rw [heq] at hb; exact hb.trans (pow_le_pow_left₀ (by linarith) jny (2 * k))
      have jav : ‖jh θ ^ (2 * k) - (((jh θ).re : ℂ)) ^ (2 * k)‖ ≤ 1 / 20 := by
        have ja1 : ‖jh θ - ((jh θ).re : ℂ)‖ = |(jh θ).im| := by
          have : jh θ - ((jh θ).re : ℂ) = ((jh θ).im : ℂ) * I := by apply Complex.ext <;> simp
          rw [this, norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one]
        have jdt : |(jh θ).im| ≤ (σ2 / 4) * θ ^ 2 := by
          have : (jh θ - (1 - ((σ2 * θ ^ 2 : ℝ) : ℂ))).im = (jh θ).im := by
            rw [Complex.sub_im, Complex.sub_im, Complex.one_im, ofReal_im, sub_zero, sub_zero]
          have : |(jh θ).im| = |(jh θ - (1 - ((σ2 * θ ^ 2 : ℝ) : ℂ))).im| := by rw [this]
          rw [this]; exact (abs_im_le_norm _).trans (jf4 θ hθ0).1
        have jeq : ‖((jh θ).re : ℂ)‖ ≤ 1 := by rwa [norm_real, Real.norm_eq_abs]
        refine (jag (2 * k) _ _ Ka jeq).trans ?_
        rw [ja1]; push_cast
        have : (σ2 / 4) * θ ^ 2 ≤ 1 / (40 * (k : ℝ)) := by
          calc (σ2 / 4) * θ ^ 2 = (1 / 4 : ℝ) * (σ2 * θ ^ 2) := by ring
            _ ≤ (1 / 4) * (1 / (10 * (k : ℝ))) := mul_le_mul_of_nonneg_left jio (by norm_num)
            _ = 1 / (40 * (k : ℝ)) := by ring
        calc 2 * (k : ℝ) * |(jh θ).im| ≤ 2 * (k : ℝ) * (1 / (40 * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left (jdt.trans this) (by positivity)
          _ = 1 / 20 := by have hk0 : (k : ℝ) ≠ 0 := by { positivity }; field_simp; norm_num
      have jmh : (7 / 10 : ℝ) ≤ (jh θ ^ (2 * k)).re := by
        have := (abs_le.mp ((abs_re_le_norm _).trans jav)).1; rw [← ofReal_pow] at this
        simp only [Complex.sub_re, ofReal_re] at this; linarith
      have jnt : |(jh θ ^ (2 * k)).im| ≤ 1 / 20 := by
        have := (abs_im_le_norm _).trans jav; rw [← ofReal_pow] at this
        simpa only [Complex.sub_im, ofReal_im, sub_zero] using this
      have hα_q : ‖αF θ‖ ≤ 1 / 4 := hα.trans (min_le_left _ _)
      have je6 : (1 / 2 : ℝ) ≤ (jh θ ^ (2 * k) * (1 + αF θ)).re := by
        rw [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im,
          zero_add]
        have h1 : (3 / 4 : ℝ) ≤ 1 + (αF θ).re := by
          linarith [(abs_le.mp ((abs_re_le_norm _).trans hα_q)).1]
        have h2 : |(jh θ ^ (2 * k)).im * (αF θ).im| ≤ (1 / 20) * (1 / 4) := by
          rw [abs_mul]; exact mul_le_mul jnt ((abs_im_le_norm _).trans hα_q)
            (abs_nonneg _) (by norm_num)
        have hm : (7 / 10 : ℝ) * (3 / 4) ≤ (jh θ ^ (2 * k)).re * (1 + (αF θ).re) :=
          mul_le_mul jmh h1 (by norm_num) (by linarith)
        linarith [(abs_le.mp h2).2]
      have jei := (abs_le.mp ((abs_re_le_norm _).trans (jco (2 * k)))).1
      simp only [Complex.sub_re] at jei; rw [Ja]; linarith
    · have hθ1 : |θ| ≤ θ1 := hθ.trans hA_θ
      have hθ0 : |θ| ≤ θ0 := hθ1.trans hθ1_0; obtain ⟨_, him, hα, jco⟩ := jf4 θ hθ0
      obtain ⟨hn1, hre⟩ := Jo θ hθ1
      have Ka : ‖jh θ‖ ≤ 1 := hn1.trans (by
        have : 0 ≤ (3 / 4 : ℝ) * σ2 * θ ^ 2 := by positivity
        linarith)
      have jnl : 0 ≤ (jh θ).re := by
        have h1 : θ ^ 2 ≤ (jb / sqrt (k : ℝ)) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg θ) hθ 2
        have h2 : (5 / 4 : ℝ) * σ2 * θ ^ 2 ≤ 1 / 2 :=
          (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hA_half
        linarith [hre, h2]
      have jjo : |(jh θ).re| ≤ 1 := (abs_re_le_norm _).trans Ka
      have jav : ‖jh θ ^ (2 * k) - (((jh θ).re : ℂ)) ^ (2 * k)‖ ≤
          2 * C_α * jb ^ 3 / sqrt (k : ℝ) := by
        have ja1 : ‖jh θ - ((jh θ).re : ℂ)‖ = |(jh θ).im| := by
          have : jh θ - ((jh θ).re : ℂ) = ((jh θ).im : ℂ) * I := by apply Complex.ext <;> simp
          rw [this, norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one]
        have jeq : ‖((jh θ).re : ℂ)‖ ≤ 1 := by rwa [norm_real, Real.norm_eq_abs]
        refine (jag (2 * k) _ _ Ka jeq).trans ?_
        rw [ja1]; push_cast
        have h3 : |θ| ^ 3 ≤ jb ^ 3 / ((k : ℝ) * sqrt (k : ℝ)) := by
          calc |θ| ^ 3 ≤ (jb / sqrt (k : ℝ)) ^ 3 := pow_le_pow_left₀ (abs_nonneg θ) hθ 3
            _ = jb ^ 3 / ((k : ℝ) * sqrt (k : ℝ)) := by rw [div_pow, pow_succ (sqrt (k : ℝ)) 2, jfs]
        calc 2 * (k : ℝ) * |(jh θ).im|
            ≤ 2 * (k : ℝ) * (C_α * (jb ^ 3 / ((k : ℝ) * sqrt (k : ℝ)))) :=
              mul_le_mul_of_nonneg_left (him.trans (mul_le_mul_of_nonneg_left h3 (le_of_lt hC_α)))
                (by positivity)
          _ = 2 * C_α * jb ^ 3 / sqrt (k : ℝ) := by
              have hk0 : (k : ℝ) ≠ 0 := by positivity
              have hs0 : sqrt (k : ℝ) ≠ 0 := ne_of_gt jd0
              field_simp
      have jmh : -(2 * C_α * jb ^ 3 / sqrt (k : ℝ)) ≤ (jh θ ^ (2 * k)).re := by
        have := (abs_le.mp ((abs_re_le_norm _).trans jav)).1; rw [← ofReal_pow] at this
        simp only [Complex.sub_re, ofReal_re] at this; linarith [pow_nonneg jnl (2 * k)]
      have hα_b : ‖jh θ ^ (2 * k) * αF θ‖ ≤ C_α * jb / sqrt (k : ℝ) := by
        rw [norm_mul, norm_pow]
        calc ‖jh θ‖ ^ (2 * k) * ‖αF θ‖
            ≤ 1 * (C_α * (jb / sqrt (k : ℝ))) := mul_le_mul (pow_le_one₀ (norm_nonneg _) Ka)
                ((hα.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left hθ (le_of_lt hC_α)))
                (norm_nonneg _) zero_le_one
          _ = C_α * jb / sqrt (k : ℝ) := by ring
      have je6 : -(jz / sqrt (k : ℝ)) ≤ (jh θ ^ (2 * k) * (1 + αF θ)).re := by
        rw [mul_add, mul_one, Complex.add_re]; have := (abs_le.mp ((abs_re_le_norm _).trans hα_b)).1
        have heq : 2 * C_α * jb ^ 3 / sqrt (k : ℝ) + C_α * jb / sqrt (k : ℝ) =
            jz / sqrt (k : ℝ) := by dsimp [jz]; ring
        linarith
      have jei := (abs_le.mp ((abs_re_le_norm _).trans (jco (2 * k)))).1
      simp only [Complex.sub_re] at jei; rw [Ja]; linarith
    · obtain ⟨_, _, hα, jco⟩ := jf4 θ (hθ2.trans hθ1_0)
      obtain ⟨hn1, _⟩ := Jo θ hθ2
      have hθ_pos : 0 < |θ| := lt_of_lt_of_le (by positivity) hθ1
      have jla : ‖jh θ‖ ^ (2 * k) ≤ 1 / (c_g * (k : ℝ) * θ ^ 2) := by
        have kc : ‖jh θ‖ ≤ exp (-((3 / 4 : ℝ) * σ2 * θ ^ 2)) :=
          hn1.trans (by linarith [add_one_le_exp (-((3 / 4 : ℝ) * σ2 * θ ^ 2))])
        calc ‖jh θ‖ ^ (2 * k)
            ≤ exp (-((3 / 4 : ℝ) * σ2 * θ ^ 2)) ^ (2 * k) :=
              pow_le_pow_left₀ (norm_nonneg _) kc (2 * k)
          _ = (exp (c_g * (k : ℝ) * θ ^ 2))⁻¹ := by
              rw [← exp_nat_mul, ← exp_neg]; congr 1; dsimp [c_g]; push_cast; ring
          _ ≤ 1 / (c_g * (k : ℝ) * θ ^ 2) := by
              rw [one_div]; refine inv_anti₀ (by rw [← sq_abs]; positivity) ?_
              linarith [add_one_le_exp (c_g * (k : ℝ) * θ ^ 2)]
      have jhh : ‖jh θ ^ (2 * k) * (1 + αF θ)‖ ≤ (5 / 4 : ℝ) / (c_g * (k : ℝ) * θ ^ 2) := by
        rw [norm_mul, norm_pow]
        have h1α : ‖(1 : ℂ) + αF θ‖ ≤ 5 / 4 := (norm_add_le _ _).trans
          (by rw [norm_one]; linarith [hα.trans (min_le_left _ _)])
        calc ‖jh θ‖ ^ (2 * k) * ‖(1 : ℂ) + αF θ‖
            ≤ (1 / (c_g * (k : ℝ) * θ ^ 2)) * (5 / 4) :=
              mul_le_mul jla h1α (norm_nonneg _) (by rw [← sq_abs]; positivity)
          _ = (5 / 4 : ℝ) / (c_g * (k : ℝ) * θ ^ 2) := by ring
      have hp_re := (abs_le.mp ((abs_re_le_norm _).trans jhh)).1
      have jei := (abs_le.mp ((abs_re_le_norm _).trans (jco (2 * k)))).1
      simp only [Complex.sub_re] at jei; rw [Ja]; linarith
  have J8 : Tendsto (fun k : ℕ => 1 / sqrt (k : ℝ)) atTop (nhds 0) := by
    have : Tendsto (fun k : ℕ => ((k : ℝ) ^ (-(1 / 2 : ℝ)))) atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    exact this.congr fun k => by rw [rpow_neg (Nat.cast_nonneg k), ← Real.sqrt_eq_rpow, one_div]
  have jaj : ∀ {ρ : ℝ}, 0 < ρ → ρ < 1 →
      Tendsto (fun k : ℕ => sqrt (k : ℝ) * ρ ^ (2 * k)) atTop (nhds 0) := by
    intro ρ hρ0 hρ1
    have h1 : ∀ᶠ k : ℕ in atTop, sqrt (k : ℝ) * ρ ^ (2 * k) ≤ (k : ℝ) * (ρ ^ 2) ^ k :=
      (Filter.eventually_ge_atTop 1).mono fun k hk => by
        rw [pow_mul]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hkk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by rw [sq]; exact_mod_cast Nat.le_mul_self k
        exact (sqrt_le_sqrt hkk).trans (le_of_eq (sqrt_sq (by linarith)))
    have h2 : Tendsto (fun k : ℕ => (k : ℝ) * (ρ ^ 2) ^ k) atTop (nhds 0) := by
      have hr : ‖ρ ^ 2‖ < 1 := by
        rw [norm_of_nonneg (sq_nonneg _)]; exact pow_lt_one₀ (le_of_lt hρ0) hρ1 (by norm_num)
      simpa using tendsto_self_mul_const_pow_of_lt_one (by positivity)
        (pow_lt_one₀ (le_of_lt hρ0) hρ1 (by norm_num))
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ => by positivity) h1 h2
  obtain ⟨Kstar, hK₀⟩ : ∃ Kstar : ℕ, ∀ k : ℕ, Kstar ≤ k → 1 ≤ k ∧ jb / sqrt (k : ℝ) ≤ θ1 ∧
      (5 / 4 : ℝ) * σ2 * (jb / sqrt (k : ℝ)) ^ 2 ≤ 1 / 2 ∧
      2 * jb * jz * (1 / sqrt (k : ℝ)) ≤ je / 4 ∧
      2 * θ1 * C_err * (sqrt (k : ℝ) * γ1 ^ (2 * k)) ≤ je / 8 ∧
      pi * C₂' * (sqrt (k : ℝ) * γ₂' ^ (2 * k)) ≤ je / 8 := by
    have ev1 := Filter.eventually_ge_atTop 1
    have ev2 := (J8.const_mul jb).eventually (ge_mem_nhds (by rw [mul_zero]; exact hθ1_pos))
    have ev3 := ((J8.const_mul jb).pow 2 |>.const_mul ((5 / 4 : ℝ) * σ2)).eventually
      (ge_mem_nhds (by norm_num : (5 / 4 : ℝ) * σ2 * (jb * 0) ^ 2 < 1 / 2))
    have ev4 := (J8.const_mul (2 * jb * jz)).eventually
      (ge_mem_nhds (show _ < je / 4 by rw [mul_zero]; positivity))
    have ev5 := ((jaj hγ1_0 hγ1_1).const_mul (2 * θ1 * C_err)).eventually
      (ge_mem_nhds (show _ < je / 8 by rw [mul_zero]; positivity))
    have ev6 := ((jaj hγ2'_0 hγ2'_1).const_mul (pi * C₂')).eventually
      (ge_mem_nhds (show _ < je / 8 by rw [mul_zero]; positivity))
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp
      (ev1.and (ev2.and (ev3.and (ev4.and (ev5.and ev6)))))
    refine ⟨K₀, fun k hk => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hK₀ k hk
    exact ⟨h1, by simpa [div_eq_mul_inv] using h2, by simpa [div_eq_mul_inv] using h3, h4, h5, h6⟩
  have jh8 : ∀ k θ, F k (-θ) = F k θ := fun k θ => by
    rw [Ja, Ja, Pb, Pb, re_sum, re_sum]; refine sum_congr rfl fun w _ => ?_
    rw [mul_one, mul_one]
    have h1 : I * ((-θ : ℝ) : ℂ) * (pu (ph w) : ℂ) =
        ((-(pu (ph w) : ℝ) * θ : ℝ) : ℂ) * I := by push_cast; ring
    have h2 : I * (θ : ℂ) * (pu (ph w) : ℂ) =
        (((pu (ph w) : ℝ) * θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [h1, h2, exp_ofReal_mul_I, exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.add_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
      sub_zero, add_zero]
    rw [show -(pu (ph w) : ℝ) * θ = -((pu (ph w) : ℝ) * θ) by ring,
      Real.cos_neg]
  have jgq : ∀ k : ℕ, Kstar ≤ k → (je / 4) / sqrt (k : ℝ) ≤ ∫ θ in (-pi / 2)..(pi / 2), F k θ := by
    intro k hk; obtain ⟨hk1, hAθ1, jj0, jcf, jk5, jju⟩ := hK₀ k hk
    have hp := jaq k hk1 hAθ1 jj0
    refine Zo (e₁ := C_err * γ1 ^ (2 * k)) (e₂ := C₂' * γ₂' ^ (2 * k)) (jd9 k) (jh8 k)
      (Real.sqrt_pos.mpr (by exact_mod_cast hk1)) j8 hc_g jgd hjb_r
      (by positivity) hθ1_pos hθ1_pi hAθ1 (by positivity) (by positivity)
      jcf (by linarith) (by linarith) hp.1 hp.2.1 (fun θ h1 h2 => ?_) (fun θ h1 h2 => ?_)
    · rw [sq_sqrt (Nat.cast_nonneg k)]; exact hp.2.2 θ h1 h2
    · rw [Ja]
      exact (abs_le.mp ((abs_re_le_norm _).trans (haway' θ h1 h2 (2 * k)))).1
  clear_value H je c_g jz; let t := u / δ
  let jk8 := zj hd t; let c_f : ℝ := (4 * (d : ℝ) * sqrt (d : ℝ)) ^ (-δ)
  have hc_f : 0 < c_f := rpow_pos_of_pos (by positivity) (-δ)
  let ju : ℝ := c_f * (je / (4 * pi * H)); have jbf : 0 < ju := by positivity
  let kp : ℕ → Type := fun k => {w : p9 pb (2 * k) // pu (ph w) = 0}
  have jdi : ∀ k : ℕ, Kstar ≤ k → ju * ((k : ℝ) ^ (-(1 / 2 : ℝ))) ≤ ∑ w : kp k,
          frobNorm (w8 hd t (ph w.1).reverse) ^ (-δ) := fun k hk => by
    have h1 := (jgq k hk).trans (jbe k)
    have h2 : (je / (4 * pi * H)) * ((k : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        ∑ w : kp k, exp (-δ * qs hd (ph w.1) pb (ps w.1) (pr hd)) := by
      have hrp : (je / 4) / sqrt (k : ℝ) =
          pi * H * ((je / (4 * pi * H)) * ((k : ℝ) ^ (-(1 / 2 : ℝ)))) := by
        rw [rpow_neg (Nat.cast_nonneg k), ← Real.sqrt_eq_rpow]; have : pi ≠ 0 := ne_of_gt pi_pos
        have : H ≠ 0 := ne_of_gt jj
        field_simp
      rw [hrp] at h1; have h3 := le_of_mul_le_mul_left h1 (mul_pos pi_pos jj)
      have jq : (∑ w : p9 pb (2 * k) with pu (ph w) = 0,
          exp (-δ * qs hd (ph w) pb (ps w) (pr hd))) =
          ∑ w : kp k, exp (-δ * qs hd (ph w.1) pb (ps w.1) (pr hd)) :=
        Finset.sum_subtype (Finset.univ.filter fun w : p9 pb (2 * k) => pu (ph w) = 0)
          (fun w => Finset.mem_filter.trans (and_iff_right (mem_univ w)))
          (fun w => exp (-δ * qs hd (ph w) pb (ps w) (pr hd)))
      rwa [jq] at h3
    calc ju * ((k : ℝ) ^ (-(1 / 2 : ℝ)))
        ≤ c_f * ∑ w : kp k, exp (-δ * qs hd (ph w.1) pb (ps w.1) (pr hd)) := by
          dsimp [ju]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 (le_of_lt hc_f)
      _ = ∑ w : kp k, c_f * exp (-δ * qs hd (ph w.1) pb (ps w.1) (pr hd)) := mul_sum _ _ _
      _ ≤ ∑ w : kp k, frobNorm (w8 hd t (ph w.1).reverse) ^ (-δ) := by
          refine sum_le_sum fun w _ => ?_
          have hhi := (w5 t (ps w.1) (pr hd)).2; rw [w.2, Int.cast_zero, mul_zero, add_zero] at hhi
          have j4 : 0 < frobNorm (w8 hd t (ph w.1).reverse) := wm (by omega) _
          have kw : ((4 * (d : ℝ) * sqrt (d : ℝ)) * exp (qs hd (ph w.1) pb
                (ps w.1) (pr hd))) ^ (-δ) ≤
              frobNorm (w8 hd t (ph w.1).reverse) ^ (-δ) := by
            rw [rpow_neg (by positivity), rpow_neg (le_of_lt j4)]
            exact inv_anti₀ (rpow_pos_of_pos j4 δ) (rpow_le_rpow (le_of_lt j4) hhi (le_of_lt hδ))
          refine le_trans (le_of_eq ?_) kw
          rw [mul_rpow (by positivity) (by positivity), ← exp_mul, mul_comm (-δ)]
  let jf2 := Σ k : ℕ, kp (k + Kstar)
  let Ψ : jf2 → (jk8 : Set (GLd d)) := fun ⟨_, w⟩ => ⟨w8 hd t (ph w.1).reverse,
      P9 hd t (by rw [Qq, w.2])⟩
  have hΨ_inj : Injective Ψ := by
    rintro ⟨k1, w₁⟩ ⟨k2, w₂⟩ heq
    have jig := Pg hd j3 (Pm (ps w₁.1)) (Pm (ps w₂.1)) (congrArg Subtype.val heq)
    have hlen : 2 * (k1 + Kstar) = 2 * (k2 + Kstar) := by rw [← Po w₁.1, jig, Po w₂.1]
    have hk : k1 = k2 := by omega
    subst hk; exact congrArg (Sigma.mk k1) (Subtype.ext (Pp jig))
  have jdg : ¬ Summable (fun k : ℕ => ju * ((k + Kstar : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro hs
    have hs1 : Summable (fun k : ℕ => ((k + Kstar : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
      simpa [inv_mul_cancel_left₀ (ne_of_gt jbf)] using hs.mul_left ju⁻¹
    have hs2 : Summable (fun k : ℕ => (k : ℝ) ^ (-(1 / 2 : ℝ))) :=
      (summable_nat_add_iff Kstar).mp hs1
    have hs3 : Summable (fun k : ℕ => ((k : ℝ) ^ (1 / 2 : ℝ))⁻¹) :=
      hs2.congr fun k => rpow_neg (Nat.cast_nonneg k) (1 / 2)
    have hp := Real.summable_nat_rpow_inv.mp hs3; norm_num at hp
  have jdm : (∑' k : ℕ, ofReal (ju * ((k + Kstar : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) = ⊤ := by
    by_contra hne
    have Kt : ∀ k : ℕ, 0 ≤ ju * ((k + Kstar : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := fun k =>
      mul_nonneg (le_of_lt jbf) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    refine jdg (summable_of_sum_range_le (c := (∑' k : ℕ,
      ofReal (ju * ((k + Kstar : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))).toReal) Kt fun M => ?_)
    have hle : ofReal (∑ k ∈ range M, ju * ((k + Kstar : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        ∑' k : ℕ, ofReal (ju * ((k + Kstar : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
      rw [ofReal_sum_of_nonneg fun k _ => Kt k]; exact sum_le_tsum (range M)
    have hsnn : 0 ≤ ∑ k ∈ range M, ju * ((k + Kstar : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
      sum_nonneg fun k _ => Kt k
    have hm := toReal_mono hne hle; rwa [toReal_ofReal hsnn] at hm
  apply eq_top_iff.mpr; rw [← jdm]
  calc (∑' k : ℕ, ofReal (ju * ((k + Kstar : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))))
      ≤ ∑' k : ℕ, ∑' w : kp (k + Kstar), ofReal (frobNorm (Ψ ⟨k, w⟩).1 ^ (-δ)) :=
        tsum_le_tsum fun k => by
          rw [tsum_fintype, ← ofReal_sum_of_nonneg fun w _ =>
            Real.rpow_nonneg (le_of_lt (wm (by omega) (Ψ ⟨k, w⟩).1)) _]
          exact ofReal_le_ofReal (jdi (k + Kstar) (by omega))
    _ = ∑' i : jf2, ofReal (frobNorm (Ψ i).1 ^ (-δ)) :=
          (ENNReal.tsum_sigma' (β := fun k : ℕ => kp (k + Kstar))
            (fun i => ofReal (frobNorm (Ψ i).1 ^ (-δ)))).symm
    _ ≤ poincareSeries (jk8 : Set (GLd d)) δ := ENNReal.tsum_comp_le_tsum_of_injective hΨ_inj
          (fun x : (jk8 : Set (GLd d)) => ofReal (frobNorm x.1 ^ (-δ)))

/-- For every dimension `d ≥ 3`, there exist a discrete two-generator free Zariski-dense subgroup
`Γ ≤ GL(d, ℝ)` with nonempty convergence set, strictly positive finite abscissa of convergence
`δ = convergenceAbscissa Γ`, and divergent Poincare series `poincareSeries Γ δ = ⊤`, together with
a normal subgroup `N ◁ Γ` contained in `SL(d, ℝ)` (hence not Zariski dense in `GL(d, ℝ)`) whose
Poincare series also diverges at `δ`: `poincareSeries N δ = ⊤`. -/
theorem exists_counterexample_of_three_le (d : ℕ) (hd : 3 ≤ d) :
    ∃ (Γ N : Subgroup (Matrix.GeneralLinearGroup (Fin d) ℝ)),
      N ≤ Γ ∧
      (∀ γ ∈ Γ, ∀ n ∈ N, γ * n * γ⁻¹ ∈ N) ∧
      Nonempty (Γ ≃* FreeGroup Bool) ∧
      DiscreteTopology Γ ∧
      IsZariskiDense (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) ∧
      (convergenceSet (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))).Nonempty ∧
      0 < convergenceAbscissa (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) ∧
      poincareSeries (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))
        (convergenceAbscissa (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))) = ⊤ ∧
      poincareSeries (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))
        (convergenceAbscissa (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))) = ⊤ ∧
      (∀ n ∈ N, (n : Matrix (Fin d) (Fin d) ℝ).det = 1) ∧
      ¬ IsZariskiDense (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) := by
  obtain ⟨δ, u, hδ, hu, jf, jaw, Kg⟩ := W6 hd
  let t : ℝ := u / δ; have ja3 : t ≠ 0 := div_ne_zero (ne_of_lt hu) (ne_of_gt hδ)
  have j5 : 0 < pe d := by
    unfold pe; have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have : 0 < log (4 * (d : ℝ)) := log_pos (by linarith)
    positivity
  have j3 : ∀ (x y : qf), x ≠ pk y → ∀ v : z5 d hd y, 0 < q4 hd x y v + t * (pg x : ℝ) :=
    fun x y hxy v => lt_of_lt_of_le (by positivity) (Kg x y hxy v)
  let Γ := ww hd t; let N := zj hd t; have jq : N ≤ Γ := fun _ hg => hg.1
  have jfw : ∀ γ ∈ Γ, ∀ n ∈ N, γ * n * γ⁻¹ ∈ N := fun γ hγ n hn => by
    refine ⟨Γ.mul_mem (Γ.mul_mem hγ hn.1) (Γ.inv_mem hγ), ?_⟩
    have kr : (γ : Matd d).det * ((γ⁻¹ : GLd d) : Matd d).det = 1 := by
      rw [← det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, det_one]
    rw [Units.val_mul, Units.val_mul, det_mul, det_mul, hn.2, mul_one, kr]
  have hZ : IsZariskiDense (Γ : Set (GLd d)) := z6 hd ja3; obtain ⟨hconv, jas⟩ := P0 hd hδ hu jf Kg
  have hNdiv : poincareSeries (N : Set (GLd d)) δ = ⊤ := Qe hd hδ jf jaw j3
  have hΓdiv : poincareSeries (Γ : Set (GLd d)) δ = ⊤ := by
    apply eq_top_iff.mpr; rw [← hNdiv]
    exact ENNReal.tsum_comp_le_tsum_of_injective
      (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))
      (f := fun x : ↥(N : Set (GLd d)) => (⟨x.1, jq x.2⟩ : ↥(Γ : Set (GLd d))))
      (fun x : ↥(Γ : Set (GLd d)) => ofReal (frobNorm x.1 ^ (-δ)))
  exact ⟨Γ, N, jq, jfw, Ql hd j3,
    discreteTopology_of_isZariskiDense (by omega) Γ hZ hconv, hZ, hconv,
    jas ▸ hδ, jas.symm ▸ hΓdiv, jas.symm ▸ hNdiv, fun _ hn => hn.2,
    Pq hd t⟩

/-- Disproof of Zestylemonzi's question (MathOverflow 393324): it is not true that for every
`d : ℕ`, every Zariski-dense subgroup `Γ ≤ GL(d, ℝ)` whose Poincare series has nonempty convergence
set and diverges at its abscissa `δ`, and every subsemigroup `N ⊆ Γ` whose Poincare series also
diverges at `δ`, `N` must be Zariski dense in `GL(d, ℝ)`. -/
theorem not_mathoverflow_393324 :
    ¬ (∀ (d : ℕ) (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin d) ℝ))
        (N : Subsemigroup (Matrix.GeneralLinearGroup (Fin d) ℝ)),
        IsZariskiDense (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) →
        (convergenceSet (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))).Nonempty →
        poincareSeries (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))
          (convergenceAbscissa (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))) = ⊤ →
        (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) ⊆ Γ →
        poincareSeries (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))
          (convergenceAbscissa (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))) = ⊤ →
        IsZariskiDense (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))) := by
  intro Jl
  obtain ⟨Γ, N, jq, _, _, _, hZ, hconv, _, hΓdiv, hNdiv, _, jmz⟩ :=
    exists_counterexample_of_three_le 3 (le_refl 3)
  exact jmz (Jl 3 Γ N.toSubmonoid.toSubsemigroup hZ hconv hΓdiv jq hNdiv)
end Mathoverflow393324

end
