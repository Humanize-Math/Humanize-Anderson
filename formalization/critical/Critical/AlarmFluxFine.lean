import Critical.AlarmFluxMicroscopic
import Critical.AlarmFluxPaid

/-! The normalized microscopic marked reading on the first tape,
before the first insertion and with all deterministic parts removed. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

  {T A : ℝ}

theorem fine (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hA : 0 ≤ A) (htest : 0 ≤ T) :
    ∃ C N₀ : ℝ, 1 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} {c : ℝ}, v.p.Born W φ L B c → N₀ ≤ v.p.i.length →
      v.p.i.strength ≤ 2*Real.pi → |c-1| * v.p.i.ε^2 * Real.sqrt v.p.i.length ≤ A →
      ∀ hu : v.site.microscopic, Entry (Base.micro hu) T C := by
  obtain ⟨H,b,N₁,hH,hb',htape⟩ := Mark.defect_tape (L := L) (B := B) W φ m h
  obtain ⟨D,N₂,hD,hM⟩ := Mark.defect_moments (L := L) W φ m hA hb
  obtain ⟨C,hC,hc⟩ := Mark.colored W φ m hl hb hb' hH htest hD
  refine ⟨C,max N₁ (max N₂ 1),hC,?_⟩
  intro s v c ho hlen hs hm hu d hd
  obtain ⟨hn₁,hn⟩ := max_le_iff.mp hlen
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn
  let x := Boot.start v
  have hw := Real.exp_pos x
  have he : Real.exp x ≤ 1 := (Boot.start_small ho).1.trans v.p.i.small.le
  have hi : 0 < v.p.r.k := (Nat.zero_le _).trans_lt v.inside
  have hr : Real.exp x ≤ v.radius := by
    refine le_of_sq_le_sq ?_ v.radius_pos.le
    rw [show (Real.exp x)^2 = _ from Boot.start_sq v,Visit.radius,
      Real.sq_sqrt (show 0 ≤ v.time from (v.p.r.pos _).le),← v.p.r.start]
    exact v.p.r.increasing (Nat.zero_le _) v.inside
  have ht := ((full v).interval (Boot.start_region v)).1
  obtain ⟨F,hF,hlocal,heq⟩ := htape ho.origin hn₁
  have hvar := hM ho hn₂ hs hm F hF heq
  have hp := d.left x hd
  change Nonempty (Increment.Marked (supply P) (reading (full v) d 0 x) v.p.i.length
    (Real.exp x/v.radius) C 8)
  rw [← defect_probe ho.origin d hd,heq]
  generalize hp' : v.p = p at *
  obtain ⟨N,i,ξ,G,hG,hn',r,_,_,_,_,_,rfl⟩ := ho
  exact hc i r hi hn₃ hw he hr ht (ordinary hn₃ _) F hF hlocal hvar _ hp

end Critical.Shield.Alarm.OffBall.Source.Mark

