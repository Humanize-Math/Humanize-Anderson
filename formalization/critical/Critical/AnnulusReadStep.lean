import Critical.AnnulusRates

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.Leg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
namespace Leg


include l hj in
theorem output_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x : UnitTorus,
      |h.output j (a n) x - h.output j z x| ≤ |θ n| * C := by
  obtain ⟨C,hC,hc⟩ := l.comparison hj
  obtain ⟨L,hL,hS⟩ := switch_exists
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hh := m.pos
  refine ⟨(L/m.H+L/(10*q.setup.δ))*(C*(2*m.H+1+6*(10*q.setup.δ))),by positivity,?_⟩
  filter_upwards [hc] with n hn
  intro x
  rw [h.output_eq hj (a n),h.output_eq hj z]
  exact (decision_change (d := h.atPoint j (a n)) (e := h.atPoint j z) (z := ())
    (s.grid.pos _) hd (mul_nonneg (abs_nonneg _) hC) (h.decision_gap hj (a n))
    (h.decision_gap hj z) hn.1 hn.2 (m.probes (Real.sqrt τ)) m.pos hL.le hS (m.width.B*Real.sqrt τ)
    (m.C*(⌊A⌋₊:ℝ)*Real.sqrt τ) x).trans_eq (by ring)

include l in
private theorem approach {K c : ℝ} {a' : ℕ → ℝ}
    (hh : ∀ᶠ n in atTop, |a' n - c| ≤ |θ n| * K) : Tendsto a' atTop (𝓝 c) := by
  have he := l.small.abs.mul_const K
  rw [abs_zero,zero_mul] at he
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hh,he.eventually (gt_mem_nhds hε)] with n hn he'
  rw [Real.dist_eq]
  exact hn.trans_lt he'

include l hj in
theorem output_vel (hs : h.Clean j z) (x : UnitTorus) :
    Tendsto (fun n => (θ n)⁻¹ • (h.output j (a n) x - h.output j z x)) atTop
      (𝓝 (h.outputRate j z 0 D x)) := by
  let r := Real.sqrt τ
  let R := m.width.B*r
  have hc : Chord θ (fun n => h.vector j (a n) x) (fun _ => h.vector j z x)
      (h.vector j z x) (h.vectorRate j z 0 D x) := by
    refine Chord.finite l.ne fun i => ?_
    have ht := l.reading_limit hj (testing (m.C*(⌊A⌋₊:ℝ)*r) x) ((m.probes r).p i x)
    refine ⟨l.ne,?_,tendsto_const_nhds,ht⟩
    have hh := (l.small.smul ht).add (tendsto_const_nhds (x:=h.vector j z x i))
    rw [zero_smul,zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [l.ne] with n hn
    rw [smul_inv_smul₀ hn]
    exact sub_add_cancel _ _
  obtain ⟨C,hC,hh⟩ := l.comparison hj
  have hr : ∀ᶠ n in atTop,
      |h.ray j (a n) R x - h.ray j z R x| ≤ |θ n| * (C * |h.ray j z R x|) := by
    filter_upwards [hh] with n hn
    rw [← mul_assoc]
    exact (VaryMatrix.pair hn.1 hn.2 (s.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
      (mul_nonneg (abs_nonneg _) hC) (h.decision_gap hj (a n)) (h.decision_gap hj z) R x).1
  have ht := hc.map (score_smooth.hasStrictFDerivAt (by simp))
  simp_rw [h.output_eq hj]
  exact ht.decision_rate (l.approach hr) tendsto_const_nhds
    (mul_nonneg hC (abs_nonneg _)) hr m.pos (mul_pos (by norm_num) q.setup.pos) (hs x)

def fixed (h : s.Room w) (j : ℕ) (u z : ℕ → Ω) :=
  activate (auxiliary s j z) (m.d.spread (Real.sqrt_pos.mpr (s.grid.pos (j+1))) (h.output j u))

private def single (h : s.Room w) (j : ℕ) (u : ℕ → Ω) : Choice Unit where
  F _ := h.output j u
  measurable := ((h.node j).measurable.comp measurable_prodMk_left).comp measurable_snd
  range _ := (h.node j).range _

include l hj in
theorem fixed_chord (hs : h.Clean j z) :
    Chord θ (fun n => fixed h j (a n) z) (fun _ => fixed h j z z)
      (fixed h j z z) (h.maskRate j z 0 D) := by
  obtain ⟨C,_,hc⟩ := l.output_bound hj
  have hf : ∀ x, Tendsto (fun n => h.output j (a n) x) atTop (𝓝 (h.output j z x)) :=
    fun x => l.approach (K:=C) (hc.mono fun _ hn => hn x)
  have hd := m.d.spread_chord (Real.sqrt_pos.mpr (s.grid.pos (j+1)))
    (a := fun n => single h j (a n)) (b := fun _ => single h j z) (c := single h j z)
    () l.ne hf (fun _ => tendsto_const_nhds) (l.output_vel hj hs) hc
  exact hd.activation (auxiliary s j z)

end Leg
end Room
end Gauge
end Critical.Shield.Method.Vary
