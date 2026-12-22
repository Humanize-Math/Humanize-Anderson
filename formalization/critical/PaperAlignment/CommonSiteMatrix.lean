import PaperAlignment.CommonSiteShift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSiteMatrixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Nondegeneracy of the actual measured matrix on the full power window. -/
theorem site_uniform_matrix (h : PeelControl W φ q m 2 B J rates tail)
    (hb : 0 < B) (hβ : β ≤ 1/100000000) (d : Family m) {ε : ℝ} (he : 0 < ε) :
    ∃ X : ℝ, ∀ {r : Rules}, X ≤ r.K → ∀ᶠ N in atTop,
      ∀ {R : ℝ}, Gain W φ m B J R (rates.height φ β J) N r →
      ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
        ⌊A⌋₊ = n → N ≤ A → A ≤ -w.1 → -w.1 < (n:ℝ)+1 → Site W φ m B J R N L n w →
        ∀ x₀ : State, (∀ i j, |G w.2.1 i j - G x₀ i j| ≤ 2*(n:ℝ)^(-ε)) →
        matrixCube (g.frozenMatrix N w x₀) (1/64) := by
  obtain ⟨X,hX⟩ := site_floor h hb hβ d
  refine ⟨X,?_⟩
  intro r hk
  filter_upwards [hX hk,site_matrix_shift hβ q.beta he P,eventually_ge_atTop (65536:ℝ)]
    with N hc hd hn
  intro R hg n L A g w hn' ha hl hu hs x₀ hx₀ i j
  obtain ⟨hG,hv⟩ := hc hg g hn' ha hl hu hs
  obtain ⟨_,_,hx⟩ := hs.gauge
  have ht := g.site_shot hb hβ ha (hl.trans (hs.top.trans hs.short))
  have hu' : -w.1 ≤ (⌊A⌋₊:ℝ)+1 := by rw [hn']; exact hu.le
  have ha' := site_actual hn hx.valid hl hu' hs.bottom ht hG hv
  obtain ⟨y,hy,hy',ht',hP⟩ := site_contact hx.valid hl hu' ht
  have h₀ := hd hn' ha hP ht' (site_kinetic hn hx.valid hs.bottom) hy hx₀ i j
  rw [hy',ht'] at h₀
  change |g.frozenMatrix N w x₀ i j - g.frozenMatrix N w w.2.1 i j| ≤ _ at h₀
  rw [ha'.matrix] at h₀
  exact (abs_sub_le _ _ _).trans ((add_le_add h₀ (hG i j)).trans (by norm_num))

#print axioms site_uniform_matrix

end Gauge
end Critical.Shield.Method.Vary
