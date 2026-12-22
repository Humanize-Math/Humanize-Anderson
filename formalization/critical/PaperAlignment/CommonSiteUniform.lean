import PaperAlignment.CommonSiteBound

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSiteUniformFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Reset LinearFlow LinearFlow.Meter
variable {c₀ : Contact (Space Ω) β}

/-- Simultaneous nondegeneracy on power windows of exponent larger than one half. -/
theorem site_uniform (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m) {ε : ℝ} (he : 1/2 < ε) :
    ∃ X : ℝ, ∀ {r : Rules}, X ≤ r.K → ∀ᶠ N in atTop,
      ∀ {R : ℝ}, Gain W φ m B J R (rates.height φ β J) N r →
      ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
        ⌊A⌋₊ = n → N ≤ A → A ≤ -w.1 → -w.1 < (n:ℝ)+1 → Site W φ m B J R N L n w →
        ∀ x₀ : State, (∀ i j, |G w.2.1 i j - G x₀ i j| ≤ 2*(n:ℝ)^(-ε)) →
        1/(8*N) ≤ g.frozenVar N w x₀ ∧ matrixCube (g.frozenMatrix N w x₀) (1/64) := by
  obtain ⟨X,hX⟩ := site_floor h hb hβ d
  obtain ⟨Y,hY⟩ := site_uniform_matrix h hb hβ d (lt_trans (by norm_num) he)
  refine ⟨max X Y,?_⟩
  intro r hk
  filter_upwards [hX ((le_max_left _ _).trans hk),hY ((le_max_right _ _).trans hk),
    site_variance_rate (W:=W) (φ:=φ) (J:=J) hb hβ d he,
    eventually_ge_atTop (65536:ℝ)] with N hc hd hu' hn
  intro R hg n L A g w hn' ha hl hu hs x₀ hx₀
  refine ⟨?_,hd hg g hn' ha hl hu hs x₀ hx₀⟩
  obtain ⟨hG,hv⟩ := hc hg g hn' ha hl hu hs
  obtain ⟨_,_,hx⟩ := hs.gauge
  have ht := g.site_shot hb hβ ha (hl.trans (hs.top.trans hs.short))
  have hs' : -w.1 ≤ (⌊A⌋₊:ℝ)+1 := by rw [hn']; exact hu.le
  have ha' := site_actual hn hx.valid hl hs' hs.bottom ht hG hv
  have h₀ := hu' g hn' ha hl hu hs x₀ hx₀
  rw [ha'.variance] at h₀
  simp only [one_div,mul_inv] at h₀ hv ⊢
  linarith only [h₀,hv]

#print axioms site_uniform

end Gauge
end Critical.Shield.Method.Vary
