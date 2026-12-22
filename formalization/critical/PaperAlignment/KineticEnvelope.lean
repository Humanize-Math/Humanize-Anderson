import PaperAlignment.KineticBulk
import PaperAlignment.KineticIdentified
import PaperAlignment.KineticRaw
import Critical.AlarmMaskEvidence

/-! The principal matrix left by isotropic testing is fixed throughout the local limit. -/
noncomputable section
namespace Critical.Modes.Anisotropic
open Filter Function MeasureTheory PAM4D FixedMass Set Shield Shield.Alarm
open Seed Shield.Alarm.Series
open Form (H)
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Topology FixedMass Matrix
local instance fixedFieldMovingUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option maxRecDepth 3100



variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {e V : EuclideanRealL2} {J : ℝ}

open Transfer
variable {F : KineticMatrix} {x : Series v z} {a : TestingScale (windows v z)}
    {k : RareWeakPDETest} {w : ℕ → H} {d : ℕ}
theorem bulk_limit (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hg : FixedLimit F v)
    (hl : Tendsto (length v) atTop atTop) (hα : a.α ≤ 1/4) (hf : x.Fields d a V)
    (f : EuclideanRealL2) (k : RareWeakPDETest) :
    Tendsto (x.bulk d f a false k) rareIteratedLimit (𝓝 (∫ y, V y*k.value y*(x.R d f) y)) := by
  obtain ⟨w,hw,hh⟩ := hf k
  obtain ⟨c,hc,ht⟩ := hw.tail b hr
  obtain ⟨γ,C,hγ,hγ',hC,hM,_⟩ := x.morrey_uniform hr hl d f
  have hs : ∀ i j, (Fᵀ*F) i j = (Fᵀ*F) j i := by
    intro i j
    have hu : (Fᵀ*F)ᵀ = Fᵀ*F := by simp
    exact congrArg (fun A : KineticMatrix => A j i) hu
  obtain ⟨D,hD⟩ := TwoLoop.Quadrature.gram (remaining_bound hg.bound hα)
    (remaining_symmetric hs _)
  have hdet := remaining_bound hg.bound hα
  rw [hD] at hdet
  have he := moving_smears (gram_nonsingular hdet) hh (x.radii_pos d) (inv_nonneg.mpr (shrink_pos q).le)
    (shrink_pos q) (shrink_lt q) (x.radii_small d) b.pos.le (by linarith only [hα])
    hγ (by linarith only [hγ']) hC hM c hc ht
  exact tendsto_rareIteratedLimit_of_fixed_limits (bulk_fixed_cube (gram_nonsingular hdet) b hr hj hg hD hα f hw) he

def moving (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop) (hg : FixedLimit F v)
    (sp : Sparse W v z) (hα : a.α ≤ 1/4) (hf : x.Fields d a V)
    (f : EuclideanRealL2) : x.Moving d f a false V where
  toMobile := b.mobile hr
  strong := aligned_strong hg.det b hr hg.matrices hj (x.charges hr sp hj d f)
  potential := bulk_limit b hr hj hg sp.large hα hf f
  defect := loss_zero hg.det b hr (weak_vanishes hf) hj hg.matrices f
  bound := b.costs hr sp hj f

theorem envelope_moved {x : Series v z} {α : ℝ} {ha : 0 < α}
    (hf : x.Envelope ha V) (hr : ∀ n, (v n).p.Origin W φ L B)
    (hj : Tendsto (fun n => (v n).j) atTop atTop)
    (hg : FixedLimit F v) (sp : Sparse W v z) (hα : α ≤ 1/4) (d : ℕ) (f : EuclideanRealL2) :
    x.Moved d f V := by
  have hp : Tendsto (fun n => (windows v z n).L) atTop atTop := by
    simpa only [one_div] using Visit.period sp.large (fun n => (hr n).high)
  obtain ⟨ρ,hρ,hh⟩ := hf.identify hr hp hj
  let a := (x.sub hρ).testing (hp.comp hρ.tendsto_atTop)
    (hj.comp hρ.tendsto_atTop) d ha.le
  have b : (x.sub hρ).Aligned d a := ⟨ha,fun _ => rfl⟩
  exact ⟨ρ,hρ,a,false,⟨moving b (fun n => hr (ρ n)) (hj.comp hρ.tendsto_atTop)
    (hg.sub hρ) (sp.sub hρ) hα (hh d) f⟩⟩


end Critical.Modes.Anisotropic
