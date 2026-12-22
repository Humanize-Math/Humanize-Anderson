import PaperAlignment.FormActualCount
import PaperAlignment.FormActualRegion
import Critical.LocalUpperEvents

/-! Apply the packing argument also to the latest inserted correction. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Method Filter
open scoped ENNReal FixedMass Topology
open Classical
local instance arcSupportLawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 520000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}


namespace Visit
variable {W φ m} (v : Visit (supply P) scope)

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def crowded (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hv : Regular v.p) (j : ℕ) (K : ℝ) :=
  {z | K < ((v.lit W hv 1 j z).card:ℝ)}

theorem restored_count (ho : v.p.Origin W φ L B) (j : ℕ) (K : ℝ) :
    (ν₀).real (restore W ⁻¹' v.crowded W ho.regular j K) =
      (supply P).real (v.crowded W ho.regular j K) := by
  rcases v with ⟨p,hp,l,hl,t,prev⟩
  change p.Origin W φ L B at ho
  obtain ⟨N,i,c,x,G,hG,hn,r,fit,start,hd,hm,hx,rfl⟩ := ho
  let a := matrixHeat G hG
  let d := matrixKinetic G hG
  let v : Visit (supply P) scope :=
    ⟨physical W φ m L B N i c x hG hn r,hp,l,hl,t,prev⟩
  let V := v.nearby 1 j
  let X := m.active W φ i r B c d a hn j
  let A := {ω | K < ((V.filter (fun u => ω ∈ X u)).card:ℝ)}
  change (ν₀).real (restore W ⁻¹' A) = (supply P).real A
  unfold A X
  simp_rw [active_eq]
  exact ArcCount.transfer_count W φ m i r j V (m.event i r B c d a hn j)
    (m.event_measurable i r B c d a hn j) K

end Visit
end Critical.Shield.Alarm
