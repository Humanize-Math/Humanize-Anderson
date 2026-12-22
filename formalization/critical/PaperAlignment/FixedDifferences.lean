import PaperAlignment.FixedMeans

/-! No change in the measurement matrix on either side. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {b : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "e" => torusOperatorMode 1
local notation "t₀" => radiusTime y

variable {v : Input} {ε : ℝ}

theorem matrix_differences (ha : A < -w.1) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (he : 0 < ε)
    (hm : ∀ k, lowProbe k → ∀ᶠ u in 𝓝[>] (0:ℝ), |∫ z, p.modeSecant h v k u z ∂ν₀| ≤ ε)
    (hc : ∀ᶠ u in 𝓝[>] (0:ℝ),
        |∫ z, p.diagCenteredMode w z*p.modeSecant h v 0 u z ∂ν₀| ≤ ε) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      (∀ i j, |g.frozenMatrix N (w+u • v) w.2.1 i j - g.frozenMatrix N w w.2.1 i j| ≤
        4*(2*ε)*u) ∧
      |g.frozenVar N (w+u • v) w.2.1 - g.frozenVar N w w.2.1| ≤ 3*(2*ε)*u := by
  have ht : Tendsto (fun u:ℝ => w+u • v) (𝓝 0) (𝓝 w) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun u:ℝ => w+u • v)).tendsto 0
  have hn : ∀ᶠ u in 𝓝 w, A ≤ -u.1 :=
    continuous_fst.neg.continuousAt.eventually (le_mem_nhds ha)
  have hw₀ : Allows β w w.2.1 := (matrix_open h hw).self_of_nhds.2.2.2
  filter_upwards [p.matrix_means h hw he hm,p.matrix_variance h hw he hc,
    (ht.eventually ((matrix_open h hw).and hn)).filter_mono nhdsWithin_le_nhds] with u hu hv hf
  have h₀ := p.matrix_law hf.1.1 hf.2 hf.1.2.2.1
  have h₁ := p.matrix_law h ha.le hw₀
  let f := Frozen.measured (supply P) (g.frozenSample (-(w+u • v).1) (w+u • v).2.1 (-N/100))
    (-N/100) w.2.1
  let a := Frozen.measured (supply P) (g.frozenSample (-w.1) w.2.1 (-N/100)) (-N/100) w.2.1
  have hd (k) (hk : lowProbe k) : |f k - a k| ≤ 2*ε*u := by
    unfold f a Frozen.measured
    rw [← (h₀ k).integral_eq,← (h₁ k).integral_eq,p.atMatrix_self h]
    exact hu k hk
  constructor
  · intro i j
    have hh (l r : Fin 4) : |TwoLoop.Physical.diff f l r - TwoLoop.Physical.diff a l r| ≤
        2*(2*ε*u) := by
      simp only [TwoLoop.Physical.diff,← sub_div,abs_div]
      refine le_trans (div_le_self (abs_nonneg _) (Difference.unit_range.1.trans
        (le_abs_self _))) ?_
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp (hd 0 (Or.inl rfl)),
        abs_le.mp (hd _ (Or.inr ⟨l,r,Or.inl rfl⟩)),abs_le.mp (hd _ (Or.inr ⟨l,r,Or.inr rfl⟩))]
    exact (matrix_change hh (G w.2.1) i j).trans_eq (by ring)
  · rw [frozenVar,frozenVar,Frozen.measuredVar,Frozen.measuredVar,
      ← (h₀ 0).variance_eq,← (h₁ 0).variance_eq,p.atMatrix_self h]
    exact hv

end Shot
end Gauge
end Critical.Shield.Method.Vary
