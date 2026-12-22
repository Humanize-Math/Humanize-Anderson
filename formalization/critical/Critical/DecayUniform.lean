import Critical.DecayKinetic
import Critical.DecayKernel
import Critical.AverageReference
import Critical.SeedScreened

/-! Choosing the exponential slope uniformly over all positive
reference radii and all partial masks with bounded cumulative cost. -/
noncomputable section
namespace Critical.Decay
open FixedMass PAM4D MeasureTheory Modes
open scoped FixedMass ComplexConjugate InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

variable {V T : UnitTorusOperator} {w B δ D : ℝ}

def Prepared (V : UnitTorusOperator) (w B : ℝ) : Prop :=
  ∀ {ψ : C(UnitTorus,ℝ)} {k : ℝ}, Gauge ψ k → 4*k*w ≤ 1 → Cost V ψ (k^2*B)

theorem Prepared.mono (h : Prepared V w B) (hB : B ≤ D) : Prepared V w D := by
  intro ψ k g h₁
  exact (h g h₁).mono (mul_le_mul_of_nonneg_left hB (sq_nonneg _))

theorem Prepared.locality (h : ∀ ψ u, V (weight ψ u) = weight ψ (V u)) :
    Prepared V w 0 := by
  intro ψ k _ _
  rw [mul_zero]
  exact Cost.locality (h ψ)

theorem Prepared.add (h : Prepared V w B) (g : Prepared T w D) : Prepared (V+T) w (B+D) := by
  intro ψ k hψ hk
  rw [mul_add]
  exact (h hψ hk).add (g hψ hk)

private theorem choose_slope {A β U : ℝ} (hd : 0 < δ) (hA : 0 ≤ A) (hβ : 0 < β)
    (hu : 0 ≤ U) : ∃ κ : ℝ, 0 < κ ∧ 4*A*κ ≤ min β 1 ∧ (A*κ)^2*U ≤ δ/2 := by
  let c := min β 1 / (4*A+1)
  let d := Real.sqrt (δ/(2*(A^2*U+1)))
  let κ := min c d
  have hc : 0 < c := by unfold c; positivity
  have hs : 0 < d := by unfold d; positivity
  have hk : 0 < κ := lt_min hc hs
  have he : κ*(4*A+1) ≤ min β 1 :=
    (le_div_iff₀ (by positivity)).mp (min_le_left c d)
  have hl := pow_le_pow_left₀ hk.le (min_le_right c d) 2
  rw [show d^2 = δ/(2*(A^2*U+1)) from Real.sq_sqrt (by positivity)] at hl
  have hm := (le_div_iff₀ (by positivity)).mp hl
  exact ⟨κ,hk,by linarith only [he,hk],by nlinarith only [hm,sq_nonneg κ]⟩

theorem uniform (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
    ∀ {Ω : Type*} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
      {G : KineticMatrix} (hG : matrixCube G (1/8)),
      b.ref.D = (matrixKinetic G hG).D → Prepared (b.V ω) w B →
      ∀ z, Error (LocalAverage.ref b ω Screen.iso (w^2)) (radial z w κ) (δ/2/w^2) := by
  obtain ⟨A,hA,hg⟩ := exists_gauge
  obtain ⟨β,M,hβ,hM,hm⟩ := free_cost
  obtain ⟨κ,hκ,h₁,h₂⟩ := choose_slope hd hA hβ (by positivity : 0 ≤ 6+B+8*M)
  refine ⟨κ,hκ,?_⟩
  intro w hw hu hπ Ω _ b ω G hG href hv z
  let k := A*κ/w
  let ψ := radial z w κ
  have hψ : Gauge ψ k := hg z hw hκ.le
  have hh : 4*k*w ≤ min β 1 := by
    rw [show 4*k*w = 4*A*κ by unfold k; field_simp; ring]
    exact h₁
  have hid := kinetic hG hψ.smooth hψ.nonneg hψ.jet
  rw [← href] at hid
  have he : Error (b.A ω) ψ (6*k^2+k^2*B) :=
    hid.add (hv hψ (hh.trans (min_le_right _ _))) (b.symm ω) (b.apply ω)
  have hf := hm hw hu hπ hψ (hh.trans (min_le_left _ _))
  rw [← Screen.corr_iso (pow_pos hw 2)] at hf
  have hs (u v : UnitTorusL2) :
      ⟪Screen.corr Screen.iso (w^2) u,v⟫_ℂ = ⟪u,Screen.corr Screen.iso (w^2) v⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right,LocalAverage.corr_self]
  refine (he.add hf hs (fun _ => rfl)).mono ?_
  rw [show 6*k^2+k^2*B+8*k^2*M = ((A*κ)^2*(6+B+8*M))/w^2 by unfold k; ring]
  exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)

end Critical.Decay

