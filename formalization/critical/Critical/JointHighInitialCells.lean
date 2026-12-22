import Critical.JointHighPrice
import Critical.JointScanIdentity

/-! Initial concentration for probes scaled to the current reading,
whose radius can lie inside an open mesh segment. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 158000


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  
   {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {p : Course (Space Ω) m}

variable {T : ℝ}

def testAt {R : ℝ} (v : Visit (law P : Measure (Space Ω)) scope) (d : Scan.Probe R T) :=
  centeredKernelStatistic (supply P) (fun z => d.eval (first v z))

variable (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (m : Method q.setup)

theorem cellsAt (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hH : 0 ≤ H) (hT : 0 ≤ T) :
    ∃ C N₀ : ℝ, 1 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} {c R : ℝ}, Real.exp (start v) ≤ R → v.p.Born W φ L B c →
      N₀ ≤ v.p.i.length → v.p.i.strength ≤ 2*Real.pi →
      |c-1| * v.p.i.ε^2 * Real.sqrt v.p.i.length ≤ H → ∀ d : Scan.Probe R T, start v ≤ d.stop →
      Nonempty (Colored (supply P) v.p.i.length (Real.exp (start v)/R) C 8 (testAt v d)) := by
  obtain ⟨K,b,N₁,hK,hb',htape⟩ := first_tape W φ m L B h
  obtain ⟨A,hA,hM⟩ := first_moments W φ m L B hH
  obtain ⟨C,hC,hc⟩ := colored W φ m hl hb hb' hK hT hA 8
  refine ⟨C,max N₁ (max 1 (max (2*Real.pi) (2*(φ.radius+3)))),hC,?_⟩
  intro s v c R hr ho hlen hi hm d hd
  obtain ⟨hn₁,hn⟩ := max_le_iff.mp hlen
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn
  obtain ⟨hπ,hε⟩ := max_le_iff.mp hn₃
  have hw := Real.exp_pos (start v)
  have hu := (start_small ho).1.trans v.p.i.small.le
  have ht := ((full v).interval (start_region v)).1
  obtain ⟨F,hF,hlocal,he⟩ := htape ho.origin hn₁
  have hvar := hM ho hn₂ hπ hε hi hm hF he 8
  rw [testAt,← d.observed_eq _ hd,he]
  have hi := lt_of_le_of_lt (Nat.zero_le _) v.inside
  have hw' := d.left _ hd
  generalize hp : v.p = p at *
  obtain ⟨N,i,ξ,G,hG,hn',u,_,_,_,_,_,rfl⟩ := ho
  exact hc i u hi hn₂ hw hu hr ht F hF hlocal hvar _ hw'

end Critical.Shield.Alarm.OffBall.Source.Boot


