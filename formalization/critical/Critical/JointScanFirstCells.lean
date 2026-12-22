import Critical.JointScanFirst
import Critical.JointScanPaid

/-! The microscopic radius divided by the visited radius vanishes.
The initial correction has independent-cell concentration for the
same normalized probes used throughout the scan. -/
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

def ratio (v : Visit (law P : Measure (Space Ω)) scope) := Real.exp (start v)/v.radius

theorem ratio_pos (v : Visit (law P : Measure (Space Ω)) scope) : 0 < ratio v :=
  div_pos (Real.exp_pos _) v.radius_pos

theorem earlier (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) :
    start v ≤ Scan.top v j :=
  Scan.log_order (full v) (Nat.zero_le (v.j-j+1)) (Nat.succ_le_succ (Nat.sub_le _ _))

theorem ratio_le (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) :
    ratio v ≤ Real.sqrt (v.stamp j/v.time) := by
  rw [Real.sqrt_div (v.stamp_pos j).le]
  have hh := Real.exp_le_exp.mpr (earlier v j)
  rw [Scan.top,Real.exp_log (Real.sqrt_pos.mpr (v.stamp_pos j))] at hh
  exact div_le_div_of_nonneg_right hh v.radius_pos.le

theorem ratio_limit {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
    (t : Timing v) : Tendsto (fun n => ratio (v n)) atTop (𝓝[>] 0) := by
  rw [nhdsWithin,tendsto_inf,tendsto_principal]
  refine ⟨?_,Eventually.of_forall fun n => ratio_pos _⟩
  have he : Tendsto (fun j => Real.sqrt (t.τ (j+1))) atTop (𝓝 0) := by
    have hg : 1 < 1+q.setup.g := lt_add_of_pos_right _ q.setup.ratio
    have hf := (tendsto_pow_atTop_atTop_of_one_lt hg).inv_tendsto_atTop.const_mul t.delay
    simpa only [mul_zero,Real.sqrt_zero,Timing.τ,div_eq_mul_inv] using hf.sqrt
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n => ha.trans (ratio_pos _),?_⟩
  intro b hb
  obtain ⟨j,hj⟩ := (he.eventually (gt_mem_nhds hb)).exists
  filter_upwards [((t.converge (j+1)).sqrt.eventually (gt_mem_nhds hj))] with n hn
  exact (ratio_le _ _).trans_lt hn

def test (v : Visit (law P : Measure (Space Ω)) scope) (d : Scan.Probe v.radius T) :=
  centeredKernelStatistic (supply P) (fun z => d.eval (first v z))

variable (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (m : Method q.setup)

theorem cells (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hH : 0 ≤ H) (hT : 0 ≤ T) :
    ∃ C N₀ : ℝ, 1 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} {c : ℝ}, v.p.Born W φ L B c →
      N₀ ≤ v.p.i.length → v.p.i.strength ≤ 2*Real.pi →
      |c-1| * v.p.i.ε^2 * Real.sqrt v.p.i.length ≤ H → ∀ d : Scan.Probe v.radius T, start v ≤ d.stop →
      Nonempty (Colored (supply P) v.p.i.length (ratio v) C 8 (test v d)) := by
  obtain ⟨K,b,N₁,hK,hb',htape⟩ := first_tape W φ m L B h
  obtain ⟨A,hA,hM⟩ := first_moments W φ m L B hH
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
  rw [test,← d.observed_eq _ hd,he]
  have hi := lt_of_le_of_lt (Nat.zero_le _) v.inside
  have hw' := d.left _ hd
  unfold ratio
  generalize hp : v.p = p at *
  obtain ⟨N,i,ξ,G,hG,hn',u,_,_,_,_,_,rfl⟩ := ho
  exact hc i u hi hn₂ hw hu hr ht F hF hlocal hvar _ hw'

end Critical.Shield.Alarm.OffBall.Source.Boot
