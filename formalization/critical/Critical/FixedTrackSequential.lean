import Critical.FixedTrackSlope

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fixedTrackSequentialInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 205000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent

open Lens.FixedTrack



namespace ProbeAt

/-- Subselect one closed mesh interval and a limiting time in that interval.
The contact at the limit need not be the first contact at that time. -/
theorem subsequence (l : ℕ → s.ProbeAt N) :
    ∃ (j : ℕ) (Z : ℝ) (σ : ℕ → ℕ), j ≤ s.grid.k ∧ -Critical.Budget.a*Z ∈ s.grid.arc j ∧
      Tendsto σ atTop atTop ∧ Tendsto (fun n => (l (σ n)).Z) atTop (𝓝 Z) ∧
      ∀ n, (l (σ n)).index = j := by
  let stages (n : ℕ) : Fin (s.grid.k+1) := ⟨(l n).index,Nat.lt_succ_of_le (l n).p.bound⟩
  obtain ⟨j,ρ,hρ,hh⟩ := CompactSpace.tendsto_subseq stages
  have he : ∀ᶠ n in atTop, stages (ρ n) = j :=
    hh.eventually (show ∀ᶠ i in 𝓝 j, i = j by simp [nhds_discrete])
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  let t (n : ℕ) := ρ (n+m)
  have ht : Tendsto t atTop atTop := hρ.tendsto_atTop.comp (tendsto_add_atTop_nat m)
  have hw (n : ℕ) : (l (t n)).Z ∈ Icc (N/2) N :=
    ⟨by linarith only [(l (t n)).window.2],(l (t n)).window.1⟩
  obtain ⟨Z,_,θ,hθ,hz⟩ := isCompact_Icc.tendsto_subseq hw
  have hi (n : ℕ) : (l (t (θ n))).index = j.val :=
    congrArg Fin.val (hm _ (Nat.le_add_left _ _))
  refine ⟨j.val,Z,t ∘ θ,Nat.le_of_lt_succ j.isLt,?_,ht.comp hθ.tendsto_atTop,hz,hi⟩
  refine isClosed_Icc.mem_of_tendsto (hz.const_mul (-Critical.Budget.a)) (.of_forall ?_)
  intro n
  rw [← hi n]
  exact (l (t (θ n))).p.arc

theorem together (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input)
    (hbad : ∀ d : s.ProbeAt N,
      (ν₀).real (hw.self_of_nhds.safe d.index)ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) :
    Truncation.Together ν₀ (fun d : s.ProbeAt N => d.slope v) w A (crudePrice m) := by
  intro l a b ha hb
  obtain ⟨j,Z,σ,hj,hy,hσ,ht,hi⟩ := subsequence l
  let k := l ∘ σ
  have hm := hw.self_of_nhds.safe_meas hj
  have hd := path_differential v hw s.surface_coupled hj
    ((ae_restrict_mem hm).mono fun _ hz => hw.self_of_nhds.safe_good hz)
  have he := hbad (k 0)
  rw [show (k 0).index = j from hi 0] at he
  have hx : (ν₀).real (hw.self_of_nhds.safe j)ᶜ * Real.exp ((crudePrice m+1)*A) ≤
      Real.exp (-A) := by
    refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hf := Truncation.uniform_cut hm (Real.exp_pos _) (Real.exp_pos _) hx
    (a:=fun n => (k n).slope v (a (σ n))) (b:=fun n => (k n).slope v (b (σ n)))
    (fun n => (k n).measurable v _) (fun n => (k n).measurable v _)
  have hh := hf (by
    filter_upwards [pointwise (l:=k) ht hj hy hi hw hd _ (ha.comp hσ),
      pointwise (l:=k) ht hj hy hi hw hd _ (hb.comp hσ)] with z hz hz'
    simpa only [Function.comp_apply,sub_sub_sub_cancel_right, sub_zero] using hz.sub hz')
  obtain ⟨n,hn⟩ := hh.exists
  exact ⟨σ n,hn⟩

end ProbeAt
end Gauge
end Critical.Shield.Method.Vary
