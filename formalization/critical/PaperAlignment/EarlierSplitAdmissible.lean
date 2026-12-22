import PaperAlignment.EarlierSplitNear

/-! Paired densities for the loci of real perturbations with Hermitian observations. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3200
set_option Elab.async false

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {S : Type} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
local notation "L₂" => Lp ℂ 2 μ


variable [TopologicalSpace S] [CompactSpace S] [OpensMeasurableSpace (S × S)]
local notation "πμ" => μ.prod μ

def admissible (T : E →ₗ[ℝ] (S × S → ℂ)) (H : Submodule ℝ E) : Submodule ℝ E where
  carrier := {x | x ∈ H ∧ Hermitian (T x)}
  zero_mem' := ⟨H.zero_mem,by simp [Hermitian]⟩
  add_mem' := by
    intro x y hx hy
    refine ⟨H.add_mem hx.1 hy.1,?_⟩
    intro u
    rw [map_add,Pi.add_apply,Pi.add_apply,hx.2 u,hy.2 u,map_add]
  smul_mem' := by
    intro c x hx
    refine ⟨H.smul_mem c hx.1,?_⟩
    intro u
    rw [map_smul,Pi.smul_apply,Pi.smul_apply,hx.2 u]
    simp only [← Complex.coe_smul,smul_eq_mul,map_mul,Complex.conj_ofReal]

theorem near_admissible (T : E →ₗ[ℝ] (S × S → ℂ)) (A B : Submodule ℝ E)
    {p q : E → ℝ} (hp : Cost p) (hq : Cost q)
    (L M : E →ₗ[ℝ] ℂ) (h : ∀ x, Continuous (T x))
    {D C : S × S → ℝ} (hD : Continuous D) (hn : ∀ u, 0 ≤ D u) (hs : ∀ u, D u.swap = D u)
    (hC : Continuous C) (hn' : ∀ u, 0 ≤ C u) (hs' : ∀ u, C u.swap = C u)
    (hL : ∀ x y, x ∈ A → y ∈ B → ‖L x - M y‖ ≤ obsSize μ D (T (x-y)) +
      ((obsSize μ C (T x) + p x) + (obsSize μ C (T y) + q y))) :
    ∃ b b' : S × S → ℂ, Integrable b πμ ∧ Integrable b' πμ ∧
      (∀ u, ‖b u‖ ≤ 2*D u + 4*C u ∧ ‖b' u‖ ≤ 2*D u + 4*C u ∧ ‖b u-b' u‖ ≤ 8*C u) ∧
      (∀ x ∈ A, Hermitian (T x) → ‖L x - (∫ u, b u*T x u ∂πμ)‖ ≤ 4*p x) ∧
      (∀ y ∈ B, Hermitian (T y) → ‖M y - (∫ u, b' u*T y u ∂πμ)‖ ≤ 4*q y) := by
  let R := (admissible T A).subtype
  let W := (admissible T B).subtype
  have hh (x : admissible T A) (y : admissible T B) := hL x.val y.val x.property.1 y.property.1
  simp only [map_sub] at hh
  obtain ⟨b,b',hb,hb',h₀,h₁,h₂⟩ :=
    near_kernel (μ:=μ) (T.comp R) (T.comp W) (hp.compose R) (hq.compose W) (L.comp R) (M.comp W)
      (fun x => h x.val) (fun y => h y.val) hD hn hs hC hn' hs'
      (fun x => x.property.2) (fun y => y.property.2) hh
  exact ⟨b,b',hb,hb',h₀,fun x hx hm => h₁ ⟨x,hx,hm⟩,fun y hy hm => h₂ ⟨y,hy,hm⟩⟩

theorem obs_mul (c : ℝ) (D : S × S → ℝ) (U : S × S → ℂ) :
    obsSize μ (fun u => c*D u) U = c*obsSize μ D U := by
  unfold obsSize
  simp_rw [mul_assoc]
  rw [integral_const_mul]

theorem obs_add {D C : S × S → ℝ} {U : S × S → ℂ}
    (hD : Continuous D) (hC : Continuous C) (hu : Continuous U) :
    obsSize μ (fun u => D u + C u) U = obsSize μ D U + obsSize μ C U := by
  unfold obsSize
  simp_rw [add_mul]
  rw [integral_add ((hD.mul hu.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hC.mul hu.norm).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]

end Critical.Shield.Method.Vary.Gauge.Board.SignedKernel
end
