import PaperAlignment.FormShortStamp
import PaperAlignment.FormShortSeries
import Critical.MeanOne

/-! The tested mean tends to zero already under the point estimates.
The first moment uses the actual short heat kernel throughout. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance thinShortVanishFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

open Contact.HeatBudget
variable {b : Visit (law P : Measure (Space Ω)) scope}


theorem short_vanishing (hm : m.Profiles)
    (hor : ∀ n, (v n).p.Origin W φ L B) (hl : Tendsto (length v) atTop atTop)
    {w z₁ c : ℝ} (hf : 0 < w) (ht : 0 < z₁) (hu : z₁ ≤ 1) (hc : 0 < c)
    (hp : PointEstimates_σ v w z₁ c)
    (hmv : MovingProbes m) (d : RareWeightedProbeFamily) {α : ℝ} (hα : 0 < α) (h₁ : σₕ ≤ α) :
    OffBall.Source.Scan.Vanishing v d hα := by
  obtain ⟨K,hK,hs⟩ := Track.Peel_σ.estimates W φ m L B hf hu hc
  obtain ⟨D,C,A,κ,γ,_,hC,_,hκ,_,h⟩ :=
    Track.slot_prices_σ W φ m L B hm ht (half_pos hc) (by decide : 0 < 1) (by decide)
  have he₀ := Spread.weighted_one hC zero_le_one hκ (by decide : 250+5 ≤ 255) (by decide)
  filter_upwards with j
  intro R Q i k
  let f := d.asLp R i
  let g := d.asLp Q k
  let C := Real.exp (2*j)
  have he : Tendsto (fun n => C*(tiny (length v n)^250)*‖g‖*‖f‖) atTop (𝓝 0) := by
    simpa only [zero_pow (show (250:ℕ) ≠ 0 by decide),mul_zero,zero_mul,Function.comp_def]
      using (((((tiny_zero.comp hl).pow 250)).const_mul C).mul_const ‖g‖).mul_const ‖f‖
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ he
  filter_upwards [hp K hK,hl.eventually hs,hl.eventually h,hl.eventually he₀] with n hn hw hv hm₀
  let r := full (v n)
  have hj : (v n).j-j ≤ r.k := Nat.sub_le _ _
  have hx : top (v n) j ∈ Icc (r.logRadius ((v n).j-j)) (r.logRadius ((v n).j-j+1)) :=
    right_mem_Icc.mpr (r.ordered _ hj)
  have hpeel : r.Peel_σ w z₁ K c (top (v n) j) := fun i hi t hti _ => hn i hi t hti
  have hw' := hw r (hor n) rfl _ hpeel
  have hv' := hv r (hor n) rfl _ hw'
  have hh := hm₀ (hv'.kernel _ hj _ hx)
    (Track.one_height_σ (v n).p.i.length_pos (hv'.slots _ hj _ hx le_rfl).1)
  unfold r at hh
  rw [top_field (hor n).regular,top_time] at hh
  rw [sub_zero,Real.norm_eq_abs]
  exact (stamp_mean_σ (hor n) hmv j hα h₁ f g).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le) (norm_nonneg _))
    (norm_nonneg _))

end Critical.Shield.Method
