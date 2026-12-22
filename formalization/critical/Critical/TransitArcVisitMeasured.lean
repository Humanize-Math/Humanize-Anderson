import Critical.TransitArcVisitTogether

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVisitMeasuredInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 610000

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



namespace VisitProbe
variable (d : s.VisitProbe) (h : s.Room w)

def evalAt (v : Input) : Option (Grid 4) → ℝ
  | none => d.p.harmonicMixed h v
  | some k => d.p.harmonicMean h v k

def jetAt (v : Input) : Option (Grid 4) → (ℕ → Ω) → ℝ
  | none => fun z => d.p.harmonicFluctuation w z * d.p.harmonicJet h v 0 z
  | some k => d.p.harmonicJet h v k

theorem test_limit (hw : ∀ᶠ u in 𝓝 w, s.Room u) (v : Input) (k : Option (Grid 4))
    (a : ℕ → Input × ℝ) (ha : Tendsto a atTop (offsets w)) :
    ∀ᵐ z ∂(ν₀).restrict (h.safe d.index),
      Tendsto (fun n => d.test v k (a n) z) atTop (𝓝 (d.jetAt h v k z)) := by
  let θ (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto θ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => (by change 0 < 1/((n:ℝ)+1); positivity)⟩
  have hu : Tendsto (fun n => (w,θ n)) atTop (offsets w) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
      (ht.mono_right nhdsWithin_le_nhds),?_⟩
    filter_upwards [ht.eventually self_mem_nhdsWithin] with n hn
    exact (show 0 < θ n from hn).ne'
  have hd := path_differential v hw s.surface_coupled d.p.bound
    ((ae_restrict_mem (h.safe_meas d.p.bound)).mono fun _ hz => h.safe_good hz)
  obtain ⟨F,hF⟩ := test_common (l:=fun _ => d) tendsto_const_nhds d.p.bound d.p.arc
    (fun _ => rfl) hw hd k
  filter_upwards [hF _ ha,hF _ hu,d.p.harmonic_safe_limit (v:=v) h (k.getD 0) hw ht]
    with z hf hu' hz
  have hill : Tendsto (fun n => d.test v k (w,θ n) z) atTop (𝓝 (d.jetAt h v k z)) := by
    cases k with
    | none => exact (tendsto_const_nhds (x:=d.p.harmonicFluctuation w z)).mul hz
    | some k => exact hz
  rw [← tendsto_nhds_unique hu' hill]
  exact hf

theorem measured {k : Option (Grid 4)} {X : ℝ} (b : s.Account X) (ha : -A ≤ d.y)
    (ht : RealAxis.HeatSymbol.time (-d.y) ≤ β/2) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hv : ‖v‖ ≤ Real.exp (10*A)) (hk : lowProbe (k.getD 0))
    (hs : (ν₀).real (h.safe d.index)ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) :
    Truncation.Measured ν₀ (d.test v k) w A (crudePrice m) (d.evalAt h v k) := by
  have hi : IntegrableOn (d.jetAt h v k) (h.safe d.index) ν₀ ∧
      IntegrableOn (fun z => d.jetAt h v k z^2) (h.safe d.index) ν₀ ∧
      (∫ z in h.safe d.index, d.jetAt h v k z^2 ∂ν₀) ≤ Real.exp (crudePrice m*A) := by
    cases k with
    | none => exact (d.p.harmonic_moment h b ha ht hw hv (k:=0) hk
        (d.p.harmonicFluctuation_meas w) (d.p.fluctuation_price b ha ht)).square
    | some k =>
      have h₀ := (d.p.harmonic_moment h b ha ht hw hv (k:=k) hk (F:=fun _ => 1)
        measurable_const (fun _ => by rw [abs_one]; exact one_le_pow₀ b.one)).square
      simp only [one_mul] at h₀
      exact h₀
  refine ⟨h.safe d.index,d.jetAt h v k,⟨h.safe_meas d.p.bound,hs,hi.1,hi.2.1,hi.2.2,
    .of_forall (d.test_meas v k),d.test_limit h hw v k⟩,?_⟩
  cases k <;> rfl

end VisitProbe
end Gauge
end Critical.Shield.Method.Vary
