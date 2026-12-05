module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace Mathoverflow393324

noncomputable def frobNorm {d : ℕ} (g : Matrix.GeneralLinearGroup (Fin d) ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ((g : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2)

noncomputable def poincareSeries {d : ℕ}
    (S : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) (s : ℝ) : ENNReal :=
  ∑' x : S, ENNReal.ofReal (frobNorm (x : Matrix.GeneralLinearGroup (Fin d) ℝ) ^ (-s))

def convergenceSet {d : ℕ} (S : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) : Set ℝ :=
  {s | poincareSeries S s < ⊤}

noncomputable def convergenceAbscissa {d : ℕ}
    (S : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) : ℝ :=
  sInf (convergenceSet S)

def IsZariskiDense {d : ℕ} (S : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) : Prop :=
  ∀ p : MvPolynomial (Fin d × Fin d) ℝ,
    (∀ g ∈ S, MvPolynomial.eval
      (fun ij : Fin d × Fin d => (g : Matrix (Fin d) (Fin d) ℝ) ij.1 ij.2) p = 0) →
    ∀ g : Matrix.GeneralLinearGroup (Fin d) ℝ, MvPolynomial.eval
      (fun ij : Fin d × Fin d => (g : Matrix (Fin d) (Fin d) ℝ) ij.1 ij.2) p = 0

theorem finite_frobNorm_ball {d : ℕ} (hd : 1 ≤ d)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin d) ℝ))
    (hZ : IsZariskiDense (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)))
    (hconv : (convergenceSet (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))).Nonempty)
    (R : ℝ) :
    {g ∈ (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) | frobNorm g ≤ R}.Finite := by
  sorry

theorem convergenceAbscissa_nonneg {d : ℕ} (hd : 1 ≤ d)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin d) ℝ))
    (hZ : IsZariskiDense (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))) :
    0 ≤ convergenceAbscissa (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) := by
  sorry

theorem discreteTopology_of_isZariskiDense {d : ℕ} (hd : 1 ≤ d)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin d) ℝ))
    (hZ : IsZariskiDense (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)))
    (hconv : (convergenceSet (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))).Nonempty) :
    DiscreteTopology Γ := by
  sorry

theorem mathoverflow_393324_of_le_one {d : ℕ} (hd : d ≤ 1)
    (Γ : Subgroup (Matrix.GeneralLinearGroup (Fin d) ℝ))
    (N : Subsemigroup (Matrix.GeneralLinearGroup (Fin d) ℝ))
    (hZ : IsZariskiDense (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)))
    (hconv : (convergenceSet (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))).Nonempty)
    (hNdiv : poincareSeries (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))
      (convergenceAbscissa (Γ : Set (Matrix.GeneralLinearGroup (Fin d) ℝ))) = ⊤) :
    IsZariskiDense (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) := by
  sorry

theorem isZariskiDense_iff_subgroup_closure {d : ℕ}
    (N : Subsemigroup (Matrix.GeneralLinearGroup (Fin d) ℝ))
    (hN : (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)).Nonempty) :
    IsZariskiDense (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) ↔
      IsZariskiDense (Subgroup.closure (N : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) :
        Set (Matrix.GeneralLinearGroup (Fin d) ℝ)) := by
  sorry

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
  sorry

theorem frobNorm_inv_dim_two (h : Matrix.GeneralLinearGroup (Fin 2) ℝ) :
    frobNorm h⁻¹ = |(h : Matrix (Fin 2) (Fin 2) ℝ).det|⁻¹ * frobNorm h := by
  sorry

noncomputable def expScaleGL {d : ℕ} (t : ℝ) (h : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Matrix.GeneralLinearGroup (Fin d) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Real.exp t • (1 : Matrix (Fin d) (Fin d) ℝ))
    (fun h0 => mul_ne_zero (pow_ne_zero (Fintype.card (Fin d)) (Real.exp_ne_zero t))
      ((Matrix.det_one (n := Fin d) (R := ℝ)).symm ▸ one_ne_zero)
      ((Matrix.det_smul (1 : Matrix (Fin d) (Fin d) ℝ) (Real.exp t)).symm.trans h0)) * h

theorem dim_two_scalar_twist_poincareSeries_le
    (Γ₀ : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ))
    (hdet : ∀ h ∈ Γ₀, |(h : Matrix (Fin 2) (Fin 2) ℝ).det| = 1)
    (χ : Γ₀ →* Multiplicative ℝ) (t : ℝ)
    (hinj : Function.Injective (fun h : Γ₀ => expScaleGL (t * Multiplicative.toAdd (χ h)) h.1))
    {s : ℝ} (hs : 0 < s) :
    poincareSeries (Γ₀ : Set (Matrix.GeneralLinearGroup (Fin 2) ℝ)) s ≤
      poincareSeries (Set.range (fun h : Γ₀ =>
        expScaleGL (t * Multiplicative.toAdd (χ h)) h.1)) s := by
  sorry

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
  sorry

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
  sorry

end Mathoverflow393324

end
