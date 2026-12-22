import PaperAlignment.EarlierFaceRows

/-! Conditional localization persists at a one-sided limit by coupling the same two copies at every point of the sequence. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierFaceLimitsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
open Shot
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


open Alarm.OffBall Alarm.Selection
open scoped ProbabilityTheory

theorem face_cond_limit {α : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α]
    [StandardBorelSpace α] {μ : Measure α} [IsProbabilityMeasure μ] (hm : m ≤ m₀)
    {F : ℕ → α → ℂ} {V : α → ℂ} {a r : ℝ} (hn : n ≠ 0)
    (ht : ∀ z, Tendsto (fun j => F j z) atTop (𝓝 (V z)))
    (hv : Bound μ n V a) (hp : ∀ j, Bound μ n (F j) a)
    (he : ∀ j, Bound μ n (fun z => F j z - (μ[F j | m]) z) r) :
    Bound μ n (fun z => V z - (μ[V | m]) z) (r+r) := by
  let G (j : ℕ) (z : α × α) := F j z.1 - F j z.2
  have hc (j : ℕ) : Bound (Twin.law μ hm) n (G j) (r+r) := by
    have hh := ((he j).lift _ (Twin.first μ hm)).sub
      ((he j).lift _ (Twin.second μ hm)) hn
    have hg := ((hp j).lift _ (Twin.first μ hm)).sub
      ((hp j).lift _ (Twin.second μ hm)) hn
    have hf : Measurable[m] (μ[F j | m]) := stronglyMeasurable_condExp.measurable
    refine hh.major hg.measured ?_
    filter_upwards [Twin.same μ hm hf] with z hz
    unfold G
    rw [hz,sub_sub_sub_cancel_right]
  have hl := (hv.lift _ (Twin.first μ hm)).sub (hv.lift _ (Twin.second μ hm)) hn
  refine Twin.jump_residual (hm:=hm) ?_ hn (hv.integral hn)
  refine ⟨(hc 0).pos,hl.measured,?_⟩
  have h₁ (z : α × α) : Tendsto (fun j => G j z) atTop (𝓝 (V z.1 - V z.2)) :=
    (ht z.1).sub (ht z.2)
  exact (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm
    (fun j => (hc j).measured) _ (.of_forall h₁)).trans
    (liminf_le_of_le (h:=fun b' hh => by
      obtain ⟨j,hj⟩ := hh.exists
      exact hj.trans (hc j).upper))

variable {r b F : ℝ} {p : PT}

theorem face_cond_post (hi : i ≤ endIndex) (hj : j < s.grid.k)
    (ht : (fz) < s.grid.logPoint s.grid.k) (hu : (fz) < b)
    (U₁ : ℝ)
    (hp : ∀ t ∈ Set.Ico (fz) b, ∀ e : s.Shot t,
      let V := d.rowEntry hi X e.bound e.arc p
      Bound ν₀ 128 V F ∧ Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U₁ p.1)).space] z) r) :
    let V := d.rowEntry hi X hj (s.grid.arc_left (j+1)) p
    Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing U₁ p.1)).space] z) (r+r) := by
  have hl : j+1 < s.grid.k := lt_of_not_ge fun h => not_le.mpr ht (s.grid.logPoint_mono h)
  have he : (fz) < s.grid.logPoint (j+1+1) := by
    by_cases h : j+1+1 < s.grid.k
    · exact s.grid.log_rise h
    exact ht.trans_le (s.grid.logPoint_mono (not_lt.mp h))
  obtain ⟨t,_,hs,hc⟩ := exists_seq_strictAnti_tendsto' (lt_min hu he)
  have ht' (n : ℕ) : t n ∈ s.grid.arc (j+1) :=
    ⟨(hs n).1.le,((hs n).2.trans_le (min_le_right _ _)).le⟩
  let V (n : ℕ) := d.rowEntry hi X hj (ht' n) p
  let U := d.rowEntry hi X hj (s.grid.arc_left (j+1)) p
  have hb (m : ℕ) : Bound ν₀ 128 (V m) F ∧
      Bound ν₀ 128 (fun z => V m z - (ν₀)[V m | (rawInfo W (testing U₁ p.1)).space] z) r := by
    have hh (l : ℕ) (hl : l ≤ s.grid.k) (ht : t m ∈ s.grid.arc l)
        (he : s.grid.firstFace (t m) = l) :
        let W₁ := d.rowEntry hi X hl ht p
        Bound ν₀ 128 W₁ F ∧ Bound ν₀ 128 (fun z => W₁ z - (ν₀)[W₁ | (rawInfo W (testing U₁ p.1)).space] z) r := by
      subst l
      exact hp (t m) ⟨(hs m).1.le,(hs m).2.trans_le (min_le_left _ _)⟩ ⟨hl,ht⟩
    exact hh _ hj (ht' m) (face_first hl (hs m).1 (ht' m).2)
  have hv (z : ℕ → Ω) : Tendsto (fun n => V n z) atTop (𝓝 (U z)) :=
    face_report_time ((h₀).contact hj (s.grid.arc_left (j+1)))
      (fun n => (h₀).contact hj (ht' n)) (fun _ => rfl) (fun _ => rfl)
        hc.neg z (forward (r₀) w.2.1.2.1 X).2.1 (d.driver hi X (j+1) z) p
  have hx : Bound ν₀ 128 U F := by
    refine ⟨(hb 0).1.pos,d.rowEntry_measured_global hi X hj (s.grid.arc_left (j+1)) p,?_⟩
    exact (MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun j => (hb j).1.measured) _ (.of_forall hv)).trans
      (liminf_le_of_le (h:=fun b' hh => by
        obtain ⟨j,hj⟩ := hh.exists
        exact hj.trans (hb j).1.upper))
  exact face_cond_limit (rawInfo W (testing U₁ p.1)).le (by decide) hv hx (fun n => (hb n).1) (fun n => (hb n).2)


end Board
end Gauge
end Critical.Shield.Method.Vary
end