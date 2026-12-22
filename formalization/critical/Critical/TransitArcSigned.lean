import Critical.TransitArcAverage
import Critical.TransitArcFluctuation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSignedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open TwoLoop.Return LinearFlow
namespace Shot
variable (p : s.Shot y)
variable {v : Input} {ε E : ℝ}

variable (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => RealAxis.HeatSymbol.time (-y)
local notation "α₀" => Meter.refSum t₀ 0
variable {X : ℝ} (b : s.Account X) {k : Grid 4} {F : (ℕ → Ω) → ℝ}

structure HarmonicSigned (v : Input) (ε : ℝ) : Prop where
  mixed : |p.harmonicMixed h v| ≤ ε
  field : ∃ a : ℝ, ∀ k, lowProbe k → |p.harmonicMean h v k - a| ≤ ε

theorem lowProbe_all {P : ℝ → Grid 4 → Prop}
    (h : ∀ k, lowProbe k → ∀ᶠ t in 𝓝[>] (0:ℝ), P t k) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k, lowProbe k → P t k := by
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j : Fin 4,
      P t (TwoLoop.Return.Difference.direction i j) ∧
        P t (-TwoLoop.Return.Difference.direction i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (h _ (.inr ⟨i,j,.inl rfl⟩)).and (h _ (.inr ⟨i,j,.inr rfl⟩))
  filter_upwards [hh,h 0 (.inl rfl)] with t hg h₀ k hk
  rcases hk with rfl | ⟨i,j,rfl|rfl⟩
  · exact h₀
  · exact (hg i j).1
  · exact (hg i j).2

include b in
theorem harmonic_pass (ha : -A ≤ y) (hs : t₀ ≤ β/2) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hv : ‖v‖ ≤ Real.exp (10*A))
    (hr : (ν₀).real (h.safe (s.grid.firstFace y))ᶜ ≤ Real.exp (-(crudePrice m+2)*A))
    (hd : p.HarmonicSigned h v ε) (hn : 1 ≤ N) (he : 4*Real.exp (-A) + ε ≤ E/(4*N)) :
    p.LowPass w v N E := by
  have hc := p.harmonic_moment h b ha hs hw hv (k:=0) (.inl rfl)
    (p.harmonicFluctuation_meas w) (p.fluctuation_price b ha hs)
  refine ⟨?_,?_⟩
  · filter_upwards [hc.average (h.safe_meas p.bound) hr] with t ht
    let x := ∫ z, p.harmonicFluctuation w z * p.harmonicSecant w v 0 t z ∂ν₀
    calc
      |x| = |(x - p.harmonicMixed h v) + p.harmonicMixed h v| := by rw [sub_add_cancel]
      _ ≤ _ := (abs_add_le ..).trans ((add_le_add ht hd.mixed).trans he)
  obtain ⟨a,h₁⟩ := hd.field
  let Q (t : ℝ) (k : Grid 4) :=
    |(∫ z, p.harmonicSecant w v k t z ∂ν₀) - p.harmonicMean h v k| ≤ 4*Real.exp (-A)
  have hg := lowProbe_all (P:=Q) fun k hk => p.harmonic_average h b ha hs hw hv hk hr
  have hp := zero_lt_one.trans_le hn
  have hε := (abs_nonneg _).trans hd.mixed
  have hE : 0 ≤ E := (by positivity : 0 ≤ (4*Real.exp (-A)+ε)*(4*N)).trans
    ((le_div_iff₀ (by positivity : 0 < 4*N)).mp he)
  filter_upwards [hg] with t ht
  refine ⟨a,fun k hk => ?_⟩
  exact (abs_sub_le _ _ _).trans ((add_le_add (ht k hk) (h₁ k hk)).trans
    (he.trans (div_le_div_of_nonneg_left hE (by norm_num) (by linarith only [hn]))))

end Shot
end Gauge
end Critical.Shield.Method.Vary
