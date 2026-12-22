import Critical.TangentSweepReach
import Critical.TangentSweepDuration
import Critical.TransitFineTrack

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepSparseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Shot Alarm.OffBall Spatial.Gate
variable [StandardBorelSpace Ω] [Nonempty Ω]


def SweepFull (h : s.Room w) (j n : ℕ) (z : ℕ → Ω) : Prop :=
  ∀ q₀ : ℝ, ∀ i < j, h.feasible z q₀ n i = Set.univ

theorem sweep_sparse (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hb : 0 < B) (hf : Family m)
    {ζ₀ : Spatial.Deep.Depth} (hc : Clipping W φ (64*ζ₀.val) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ 2*β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, ∀ᶠ A in atTop,
      ∀ {s : Gauge W φ m B A} {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u),
      w ∈ Plate β J A → ∀ {y : ℝ} (_p : s.Shot y), y ≤ -β*A →
      s.BeforeShot w y (2*R) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-(6*ζ₀.val)*A) ∧
        ∀ z ∉ E, hw.self_of_nhds.SweepFull (s.grid.firstFace y) n z := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (sweep_plate W φ m hb hf hc hT hh hδ hu hg)]
    with R hr
  filter_upwards [hr] with J hJ
  obtain ⟨n,γ,hγ,he⟩ := hJ
  obtain ⟨l,hl⟩ := exists_nat_gt (4/γ)
  have hl' : 4 < (l:ℝ)*γ := (div_lt_iff₀ hγ).mp hl
  have hg' := Real.log_pos (lt_add_of_pos_right (1:ℝ) q.setup.ratio)
  obtain ⟨d,hd⟩ := exists_nat_gt (2/Real.log (1+q.setup.g))
  have hd' := (div_lt_iff₀ hg').mp hd
  refine ⟨(n+1)*l+(d+1),?_⟩
  filter_upwards [he,Gauge.account W φ m B] with A ha hm s w hw hp y p hy hs
  let h := hw.self_of_nhds
  let k := s.grid.firstFace y - (d+1)
  have hb : s.grid.firstFace y ≤ k+(d+1) := by unfold k; omega
  suffices hh : ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ 2*Real.exp (-(6*ζ₀.val)*A) ∧
      ∀ z ∉ E, h.SweepFull k ((n+1)*l) z by
    obtain ⟨E,hE,hp',hz⟩ := hh
    exact ⟨E,hE,hp',fun z hv t i hi => h.sweep_tail (d:=d+1) z (hz z hv) t i (hi.trans_le hb)⟩
  by_cases hk : k = 0
  · rw [hk]
    exact ⟨∅,MeasurableSet.empty,by simp; positivity,
      fun z _ t i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  have hx : k+d < s.grid.firstFace y := by unfold k at *; omega
  have hx' := hx.trans_le p.bound
  have h₁ := (s.grid.logPoint_mono hx.le).trans p.arc.1
  have ht' := sweep_advance s hx'
  rw [←ht'] at h₁
  have h₂ : s.grid.logPoint k < y := by linarith only [h₁,hd']
  have h₃ : s.grid.logPoint k ≤ -β*A-1 := by linarith only [h₁,hd',hy]
  have h₄ : Through (s.rolling (-w.1) w.2.1) P (s.grid.logPoint k) (2*R) :=
    fun i hi t h ht => (s.ratio_le w i t _).mp (hs i hi t h (ht.trans_lt h₂))
  have h₅ := (Nat.le_add_right k d).trans hx'.le
  obtain ⟨E,hE,hp',hz⟩ := ha hw h₅ hp h₃ h₄
  exact ⟨E,hE,hp',fun z hv => h.sweep_full (hz z hv) h₅ (hm s) hγ hl'⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
