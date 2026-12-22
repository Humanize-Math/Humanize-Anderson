import PaperAlignment.PrefixThermalClose
import PaperAlignment.PrefixLogInterior

/-! Simultaneous uniform mean and covariance estimates before the final face. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance thinInterior1Fact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : ThermalRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}

variable {R C D M Ψ : ℝ}




open Force.Mean.LogBound (firstRate)

theorem log_interior_σ (h : PeelControl_σ W φ q m L B J rates e)
    (hu : e.z ≤ 1) (hm : m.Profiles) (hmv : MovingProbes m) (hb : 0 < B) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
    ∀ᶠ N in atTop, ∀ {a : Course (Space Ω) m}, a.i.length = N →
      AdmissibleRecord W φ q m L B J a → ∀ j < a.r.k, priorSafe a P j →
      ∀ x ∈ a.r.arc j,
      nearCap a P (rates.height φ β J*a.i.variance) (coupling a.i.strength a.i.ε) j x →
      value_σ a P j x ≤ C*firstRate N ∧
      weight_σ a P j x ≤ D/N*Real.exp (-(x-a.r.logPoint 0))^2 + D/N*firstRate N := by
  obtain ⟨C,D,M,hC,hD,hM,h₀⟩ := log_under_cap_σ h hu hm hmv hb
  let T := factor C D M q.setup.loss.K
  have ht : 0 < T := factor_pos hC hD hM q.setup.loss.pos.le
  refine ⟨T,D*(1+T),ht.le,by positivity,?_⟩
  filter_upwards [h₀,eventually_ge_atTop (1:ℝ),tiny_margins (2*C)] with N hf hn hs
  intro a ha hr j hj hp x hx hc
  subst N
  have hb₀ := hf rfl hr j hj hp x hx hc
  have hh (l : ℕ) (s : ℝ) (hl : Before a j x l s) : value_σ a P l s ≤ T*firstRate a.i.length := by
    have hu := hl.1.trans_lt hj
    have safe : priorSafe a P l := fun i hi => hp _ (hi.trans_le hl.1)
    have h₁ := hf rfl hr l hu safe s hl.2.1 (earlier hc hl.1 hl.2.1 hl.2.2)
    exact log_gronwall_σ h₁ hl.2.1 hn hC hD hM q.setup.loss.pos.le
      (lifespan hr hu safe hl.2.1) hs
  have hN := a.i.length_pos
  have hpos := (inv_nonneg.mpr hN.le).trans (Mean.LogBound.inv_rate hn)
  refine ⟨hh j x (.refl hx),?_⟩
  have hw := hb₀.pair j x (.refl hx) (T*firstRate a.i.length) (by positivity)
    (fun l hl s hs hst => hh _ _ ⟨hl,hs,hst⟩)
  have he : D ≤ D*(1+T) := le_mul_of_one_le_right hD (le_add_of_nonneg_right ht.le)
  refine hw.trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right he hN.le)
    (sq_nonneg (Real.exp (-(x-a.r.logPoint 0))))
  have h₂ := mul_le_mul_of_nonneg_left (Mean.LogBound.second_rate hn) hD
  rw [add_assoc]
  refine add_le_add h₁ ((add_le_add h₂ le_rfl).trans_eq ?_)
  rw [div_eq_mul_inv,div_eq_mul_inv]
  ring

end MeanPath
end Critical.Shield.Method
