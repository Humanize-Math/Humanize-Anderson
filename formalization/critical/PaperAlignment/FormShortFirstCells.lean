import Critical.JointScanFirstCells
import PaperAlignment.FormShortFirst
import PaperAlignment.FormShortArcs

/-! Microscopic cell bounds on the variable-width weighted probe. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
local instance thinSelection111Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  
   {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {p : Course (Space Ω) m}

variable {T : ℝ}

def test_σ (v : Visit (law P : Measure (Space Ω)) scope) (d : Scan.Probe_σ v.radius T) :=
  centeredKernelStatistic (supply P) (fun z => d.eval (first v z))

variable (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (m : Method q.setup)

theorem cells_σ (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hH : 0 ≤ H) (hT : 0 ≤ T) :
    ∃ C N₀ : ℝ, 1 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} {c : ℝ}, v.p.Born W φ L B c →
      N₀ ≤ v.p.i.length → v.p.i.strength ≤ 2*Real.pi →
      |c-1| * v.p.i.ε^2 * Real.sqrt v.p.i.length ≤ H → ∀ d : Scan.Probe_σ v.radius T, start v ≤ d.stop →
      Nonempty (Colored (supply P) v.p.i.length (ratio v) C 8 (test_σ v d)) := by
  obtain ⟨K,b,N₁,hK,hb',htape⟩ := first_tape_σ W φ m L B h
  obtain ⟨A,hA,hM⟩ := first_moments_σ W φ m L B hH
  obtain ⟨C,hC,hc⟩ := colored W φ m hl hb hb' hK hT hA 8
  refine ⟨C,max N₁ (max 1 (max (2*Real.pi) (2*(φ.radius+3)))),hC,?_⟩
  intro s v c ho hlen hi hm d hd
  obtain ⟨hn₁,hn⟩ := max_le_iff.mp hlen
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn
  obtain ⟨hπ,hε⟩ := max_le_iff.mp hn₃
  have hw := Real.exp_pos (start v)
  have hu := (start_small ho).1.trans v.p.i.small.le
  have hr := (Real.exp_le_exp.mpr (earlier v 0)).trans (Scan.top_le (v := v) 0)
  have ht := ((full v).interval (start_region v)).1
  obtain ⟨F,hF,hlocal,he⟩ := htape ho.origin hn₁
  have hvar := hM ho hn₂ hπ hε hi hm hF he 8
  rw [test_σ,← d.observed_eq_σ _ hd,he]
  have hi := lt_of_le_of_lt (Nat.zero_le _) v.inside
  have hw' := d.left _ hd
  unfold ratio
  generalize hp : v.p = p at *
  obtain ⟨N,i,ξ,G,hG,hn',u,_,_,_,_,_,rfl⟩ := ho
  exact hc i u hi hn₂ hw hu hr ht F hF hlocal hvar _ hw'

end Critical.Shield.Alarm.OffBall.Source.Boot
