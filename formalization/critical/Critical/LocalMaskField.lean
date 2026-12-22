import Critical.LocalMaskRadius

/-! Locality for the physical clipped potential and the mollified fields
on the common probability space of the seed construction. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (B : ℝ) (i : Cutoff) (c : ℝ) (d : Kinetic)

def clipped (ω : Ω × ℝ) :=
  clampedPotential B i.strength i.ε (Resampling.field φ W i ω)

theorem agree_clipped {x : UnitTorus} {R : ℝ} {u v : Ω × ℝ}
    (h : ∀ z ∈ testing R x, clipped W φ B i u z = clipped W φ B i v z) :
    AgreeOn ((Seed.sample φ W B i c d).A u) ((Seed.sample φ W B i c d).A v) x R := by
  intro f hf
  let V (ω : Ω × ℝ) := clipped W φ B i ω - ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ)
  have he : torusMultiplication (V u) (f:UnitTorusL2) =
      torusMultiplication (V v) (f:UnitTorusL2) := by
    apply Lp.ext
    filter_upwards [hf,torusMultiplication_coe (V u) (f:UnitTorusL2),
      torusMultiplication_coe (V v) (f:UnitTorusL2)] with z hz hu hv
    rw [hu,hv]
    by_cases h₀ : z ∈ testing R x
    · simp only [V,ContinuousMap.sub_apply,h z h₀]
    · rw [hz h₀,mul_zero,mul_zero]
  rw [Screen.form,Screen.form,Sample.apply,Sample.apply,Seed.potential,Seed.potential,
    ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply]
  change (⟪d.D f + -torusMultiplication (V u) f,(f:UnitTorusL2)⟫_ℂ).re =
    (⟪d.D f + -torusMultiplication (V v) f,(f:UnitTorusL2)⟫_ℂ).re
  rw [he]

theorem clipped_eq {x : UnitTorus} {u v : Ω × ℝ}
    (h : (Resampling.field φ W i u x).re = (Resampling.field φ W i v x).re) :
    clipped W φ B i u x = clipped W φ B i v x := by
  simp only [clipped,clampedPotential,ContinuousMap.coe_mk,h]

namespace Method
variable {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (a : RealAxis.HeatSymbol)
  {j : ℕ} {u v : Space Ω} {x : UnitTorus}

def neighborhood (n : ℝ) (j : ℕ) (x : UnitTorus) :=
  testing (m.dependency*n*Real.sqrt (r.t (j+1))) x

def auxValue (k : ℕ) (u : Space Ω) (z : UnitTorus) :=
  (m.d.φ.sample (Seed.copy W (k+1)) (Real.sqrt (r.t (k+1))) u.1 z).re

theorem input_eq {k : ℕ} {z : UnitTorus} (h : m.auxValue W r k u z = m.auxValue W r k v z) :
    m.input W r n k u z = m.input W r n k v z := by
  rw [input,input,aux_apply,aux_apply]
  exact congrArg (fun t => n⁻¹ * Real.sqrt (r.t (k+1)) ^ 2 * t) h

theorem coincide_clipped
    (h : ∀ z ∈ m.neighborhood r n j x, clipped (Seed.copy W 0) φ B i u z =
      clipped (Seed.copy W 0) φ B i v z)
    (he : ∀ k < j, ∀ z ∈ m.neighborhood r n j x,
      m.auxValue W r k u z = m.auxValue W r k v z) :
    m.Coincide W r n (Seed.sample φ (Seed.copy W 0) B i c d) j x u v :=
  ⟨agree_clipped (Seed.copy W 0) φ B i c d h,fun k hk z hz => m.input_eq W r (he k hk z hz)⟩

theorem coincide_field
    (h : ∀ z ∈ m.neighborhood r n j x, (Resampling.field φ (Seed.copy W 0) i u z).re =
      (Resampling.field φ (Seed.copy W 0) i v z).re)
    (he : ∀ k < j, ∀ z ∈ m.neighborhood r n j x,
      m.auxValue W r k u z = m.auxValue W r k v z) :
    m.Coincide W r n (Seed.sample φ (Seed.copy W 0) B i c d) j x u v :=
  m.coincide_clipped W φ B i c d r
    (fun z hz => clipped_eq _ _ _ _ (h z hz)) he

theorem physical_local (hn : 0 < n) (hn' : 1 ≤ n) (hj : j < r.k)
    (h : ∀ z ∈ m.neighborhood r n j x, clipped (Seed.copy W 0) φ B i u z =
      clipped (Seed.copy W 0) φ B i v z)
    (he : ∀ k < j, ∀ z ∈ m.neighborhood r n j x,
      m.auxValue W r k u z = m.auxValue W r k v z)
    (hc : m.auxValue W r j u x = m.auxValue W r j v x) :
    let b := Seed.sample φ (Seed.copy W 0) B i c d
    let l := m.prior W r a hn b j
    let p := (m.rule W r a n).paint r hn b
    (m.test r a n j l).F u x = (m.test r a n j l).F v x ∧
    (m.alarm r a n j l x u ↔ m.alarm r a n j l x v) ∧ p.m j u x = p.m j v x := by
  have hh := m.coincide_clipped W φ B i c d r h he
  exact ⟨hh.decision a hn hn' hj,hh.alarm a hn hn' hj,hh.mask a hn hn' hj (m.input_eq W r hc)⟩

end Method
end Critical.Shield
