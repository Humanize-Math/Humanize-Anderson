import Critical.TransitPointSum

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointMaskInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


open scoped ContinuousMap

/-- The extra direction in potential coordinates. Beyond the already chosen
Gaussian direction there are only derivatives of the later mask amplitudes. -/
def moved (i j : ℕ) (U : (ℕ → Ω) → UnitTorusOperator)
    (Q : ℕ → (ℕ → Ω) → C(UnitTorus,ℝ)) (z : ℕ → Ω) :=
  U z + ∑ l ∈ Finset.Ico i j, s.update l (Q l z)

variable {v : Input} {U V : (ℕ → Ω) → UnitTorusOperator}
  {Q : ℕ → (ℕ → Ω) → C(UnitTorus,ℝ)} {D : ℝ}

def amplitudeAt (h : s.Room w) (v : Input) (Q : ℕ → (ℕ → Ω) → C(UnitTorus,ℝ))
    (l : ℕ) (z : ℕ → Ω) :=
  h.maskRate l z v (h.jet v s.surface l z) + Q l z

theorem update_sum {i j : ℕ} (hi : i ≤ j) (z : ℕ → Ω) :
    h.jet v s.surface j z + moved (s := s) i j U Q z - (h.jet v s.surface i z + U z) =
      ∑ l ∈ Finset.Ico i j, s.update l (amplitudeAt h v Q l z) := by
  induction hi with
  | refl => simp [moved]
  | @step j hle ih =>
    rw [show h.jet v s.surface (j+1) z = h.jet v s.surface j z +
        s.update j (h.maskRate j z v (h.jet v s.surface j z)) by rfl]
    unfold moved at ih ⊢
    rw [Finset.sum_Ico_succ_top hle,Finset.sum_Ico_succ_top hle,← ih,amplitudeAt,map_add]
    abel

theorem moved_cost (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hi : i₀ ≤ j₀)
    (hm : AEStronglyMeasurable V ν) (hu : AEStronglyMeasurable U ν)
    (he : V =ᵐ[ν] moved (s := s) i₀ j₀ U Q)
    (ht : ∀ l ∈ Finset.Ico i₀ j₀, Cost ν (fun z => ‖amplitudeAt h v Q l z‖^2) D) :
    Cost ν (fun z => ‖p.shiftedJet h v V z - r.shiftedJet h v U z‖^2)
      (price s i₀ j₀ * D) := by
  have ha := h.jet_meas hw p.bound v
  have hb : AEStronglyMeasurable (h.jet v s.surface i₀) ν :=
    (h.jet_meas hw r.bound v).mono_measure (Measure.restrict_mono (later_safe h hi) le_rfl)
  refine sum_cost (u := fun l z => ‖amplitudeAt h v Q l z‖)
    (S := Finset.Ico i₀ j₀) (c := priceAt s) ((ha.add hm).sub (hb.add hu)) ?_
    (fun l _ => div_nonneg q.setup.nonneg (s.grid.pos (l+1)).le) ht
  filter_upwards [he] with z hz
  change ‖h.jet v s.surface j₀ z + V z - (h.jet v s.surface i₀ z+U z)‖ ≤ _
  rw [hz,update_sum h hi]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ =>
    update_norm s l _ (norm_nonneg _) ?_)
  intro t
  exact (Real.norm_eq_abs _).ge.trans ((amplitudeAt h v Q l z).norm_coe_le_norm t)

end Gauge.Shot
end Critical.Shield.Method.Vary
