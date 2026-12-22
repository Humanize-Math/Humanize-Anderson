import Critical.ClockDiagonalVariance

/-! Recovering the drift-corrected physical matrix and variance from the mode estimates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance diagonalChangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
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


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable {X : ℝ} (p : g.Shot (-N/100)) (h : g.Room w) (b : g.Large X N)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)



variable {v : Input} {ε : ℝ}

theorem secant_mean (v : Input) (k : Grid 4) :
    ∀ᶠ u in 𝓝 (0:ℝ),
    (∫ z, p.modeSecant h v k u z ∂ν₀) =
      ((∫ z, p.observedMode k (w+u • v) z ∂ν₀)-(∫ z, p.fixedMode h v k u z ∂ν₀))/u := by
  filter_upwards [(p.fixed_bounded h v k).moment ν₀] with u hu
  simp only [modeSecant,integral_div,
    integral_sub (p.mode_finite _ _) (hu.integrable (by norm_num))]

theorem low_differences (he :
    ∀ k, lowProbe k → ∀ᶠ u in 𝓝[>] (0:ℝ), |∫ z, p.modeSecant h v k u z ∂ν₀| ≤ ε) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ k, lowProbe k → |(∫ z, p.observedMode k (w+u • v) z ∂ν₀) -
        (∫ z, p.fixedMode h v k u z ∂ν₀)| ≤ ε*u := by
  let H := fun u k => |(∫ z, p.observedMode k (w+u • v) z ∂ν₀) -
     (∫ z, p.fixedMode h v k u z ∂ν₀)| ≤ ε*u
  have hh (k) (hk : lowProbe k) : ∀ᶠ u in 𝓝[>] (0:ℝ), H u k := by
    filter_upwards [he k hk,(p.secant_mean h v k).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hi hn
    have hu' : 0 < u := hn
    rw [hi,abs_div,abs_of_pos hu',div_le_iff₀ hu'] at hu
    exact hu
  have h₁ : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ i j, H u (Difference.direction i j) ∧
      H u (-Difference.direction i j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (hh _ (Or.inr ⟨i,j,Or.inl rfl⟩)).and (hh _ (Or.inr ⟨i,j,Or.inr rfl⟩))
  filter_upwards [hh 0 (Or.inl rfl),h₁] with u hu hf
  rintro k (rfl | ⟨i,j,hk|hk⟩)
  · exact hu
  · rw [hk];exact (hf i j).1
  · rw [hk];exact (hf i j).2

theorem physical_differences (ha : A < -w.1) (hw : ∀ᶠ u in 𝓝 w, g.Room u)
    (he : 0 < ε)
    (hm : ∀ k, lowProbe k → ∀ᶠ u in 𝓝[>] (0:ℝ), |∫ z, p.modeSecant h v k u z ∂ν₀| ≤ ε)
    (hc : ∀ᶠ u in 𝓝[>] (0:ℝ),
        |∫ z, p.diagCenteredMode w z*p.modeSecant h v 0 u z ∂ν₀| ≤ ε) :
    ∀ᶠ u in 𝓝[>] (0:ℝ),
      (∀ i j, |g.movingEntry N i j (w+u • v) - g.frozenMatrix N w (w.2.1+u • v.2.1) i j| ≤
        4*ε*u) ∧
      |g.scanVar (-(w+u • v).1) (w+u • v).2.1 (-N/100) -
        g.frozenVar N w (w.2.1+u • v.2.1)| ≤ 3*ε*u := by
  have ht : Tendsto (fun u:ℝ => w+u • v) (𝓝 0) (𝓝 w) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun u:ℝ => w+u • v)).tendsto 0
  have hn : ∀ᶠ u in 𝓝 w, A ≤ -u.1 :=
    continuous_fst.neg.continuousAt.eventually (le_mem_nhds ha)
  have hg := (ht.eventually (hw.and hn)).and (p.fixed_law h ha.le v)
  filter_upwards [p.low_differences h hm,p.variance_motion h hw he hc,
    hg.filter_mono nhdsWithin_le_nhds] with u hu hv hf
  obtain ⟨⟨h₁,h₂⟩,hl⟩ := hf
  let f := g.scanMean (-(w+u • v).1) (w+u • v).2.1 (-N/100)
  let a := Frozen.measured (supply P) (g.frozenSample (-w.1) w.2.1 (-N/100))
    (-N/100) (w.2.1+u • v.2.1)
  have hd (k) (hk : lowProbe k) : |f k - a k| ≤ ε*u := by
    unfold f a Frozen.measured
    rw [p.mean_eq k h₁ h₂,← (hl k).integral_eq]
    exact hu k hk
  constructor
  · intro i j
    have hh (l r : Fin 4) : |TwoLoop.Physical.diff f l r - TwoLoop.Physical.diff a l r| ≤
        2*(ε*u) := by
      simp only [TwoLoop.Physical.diff,← sub_div,abs_div]
      refine le_trans (div_le_self (abs_nonneg _) (Difference.unit_range.1.trans
        (le_abs_self _))) ?_
      rw [abs_le]
      constructor <;> linarith only [abs_le.mp (hd 0 (Or.inl rfl)),
        abs_le.mp (hd _ (Or.inr ⟨l,r,Or.inl rfl⟩)),abs_le.mp (hd _ (Or.inr ⟨l,r,Or.inr rfl⟩))]
    exact (matrix_change hh (G (w.2.1+u • v.2.1)) i j).trans_eq (by ring)
  · rw [p.variance_eq h₁ h₂,frozenVar,Frozen.measuredVar,← (hl 0).variance_eq]
    exact hv

end Shot
end Gauge
end Critical.Shield.Method.Vary
