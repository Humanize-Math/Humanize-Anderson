import Critical.AnnulusFrozenDifferential
import Critical.MeterJetMeas

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenMeasFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 120000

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
namespace Room
open scoped ContinuousMap
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {i l n f o a b : ℕ} {u σ H η : ℝ} {μ : Measure (ℕ → Ω)}
  {h : s.Room w} {E : Set (ℕ → Ω)} {T : (ℕ → Ω) → Op}
local notation "touching" => fun x => h.frozen_touch l x \ E
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)


variable (h : s.Room w)
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

local instance frozenMeasSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance frozenBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

theorem frozenMask_meas (j : ℕ) : StronglyMeasurable (h.frozenMask j) := by
  let f := m.rule W s.grid (decisionMatrix) ⌊A⌋₊
  exact ((f.meas j (h.frozenStage j)).comp (restore_measurable W)).stronglyMeasurable

theorem frozenV_meas (j : ℕ) : StronglyMeasurable (h.frozenV j) := by
  induction j with
  | zero =>
    rw [funext h.frozen_zero]
    exact s.potential_meas 0 w
  | succ k ih =>
    rw [funext (h.frozen_evolve k)]
    exact ih.add ((s.update k).continuous.comp_stronglyMeasurable (h.frozenMask_meas k))

theorem frozen_later {j k : ℕ} (hj : j ≤ k) : h.frozenSafe k ⊆ h.frozenSafe j := by
  intro z hz h'
  apply hz
  rcases h' with hr|hr
  · exact Or.inl hr
  obtain ⟨l,hl,hr⟩ := mem_iUnion₂.mp hr
  exact Or.inr (mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr ((Finset.mem_range.mp hl).trans_le hj),hr⟩)

theorem frozenJet_meas (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (v : Input) : AEStronglyMeasurable (h.frozenJet v s.surface j) ((ν₀).restrict (h.frozenSafe j)) := by
  let θ (n : ℕ) := 1/((n:ℝ)+1)
  have he : Tendsto θ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto (fun n => w + θ n • v) atTop (𝓝 w) := by
    simpa only [zero_smul,add_zero] using
      (tendsto_const_nhds (x:=w)).add (he.smul (tendsto_const_nhds (x:=v)))
  classical
  let a (n : ℕ) := if s.Room (w + θ n • v) then w + θ n • v else w
  have ha (n : ℕ) : s.Room (a n) := by
    unfold a
    split
    · assumption
    · exact h
  have hh : (fun n => w + θ n • v) =ᶠ[atTop] a :=
    (ht.eventually hw).mono fun _ hn => (if_pos hn).symm
  have ch : Chord θ a (fun _ => w) w v := by
    have hn (n) : θ n ≠ 0 := by unfold θ; positivity
    refine ⟨.of_forall hn,ht.congr' hh,tendsto_const_nhds,tendsto_const_nhds.congr' ?_⟩
    filter_upwards [hh] with n h'
    rw [← h',add_sub_cancel_left,inv_smul_smul₀ (hn n)]
  have hd := h.frozenDifferential v hw s.surface_coupled hj ha (fun _ => h) ch
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => ?_)
    (hd.mono (fun _ hz => hz.vel))
  exact ((((ha n).frozenV_meas j).sub (h.frozenV_meas j)).const_smul (θ n)⁻¹).aestronglyMeasurable

end Room
end Gauge
end Critical.Shield.Method.Vary
