import Critical.ClockWickClock
import Critical.ClockWickCompare

/-! The leading mass is recovered by backward comparison on the genuine retained arcs. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Character
variable {b : Visit (law P : Measure (Space Ω)) scope}

variable {r : b.Retained} {j : ℕ} {t : ℝ}


open TwoLoop.Physical TwoLoop.Quadrature TwoLoop.Return.Difference

variable {N δ : ℝ}




open WickPrefix



theorem PeelControl.pinned_mass (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {G : KineticMatrix}, b.p.a.ω = matrixSymbol G → (∀ i j, G i j = G j i) →
        matrixCube G (1/32) → ∀ r : b.Retained, ∀ {u : ℝ}, u ≤ r.logRadius (r.k+1) →
          ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)), t ≤ u →
            1000000000000*|Pin.bulk r G j t| ≤
              2*(tiny N^736 + Real.exp (-(t-r.logRadius 0)) + Real.exp (-(u-t))) := by
  obtain ⟨H,hH,hp⟩ := projected_pair (scope:=scope) h hb d
  let C := |rates.height φ β J| * 64
  let D := |rates.L| *(2*Real.pi)^2
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hh := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)).eventually
    (eventually_ge_atTop (1000000:ℝ))
  filter_upwards [hp,hh,balance_clock (scope:=scope) (W:=W) (φ:=φ) (L:=L+1) (B:=B) q.setup.beta,
    balance_cost hC hD hH,balance_small (C:=C) (D:=D),h.variance_speed (scope:=scope) hb d,
    h.profile_uniform (scope:=scope) hb d,h.jump_pay (scope:=scope) d,
    h.zero_budget (scope:=scope) d,eventually_ge_atTop (128:ℝ)]
    with N hp hc hh hc' hs hf hr h₀ h₁ hN
  intro b hl hv G ha hsym hG r u hu
  subst N
  have hN' := b.p.i.length_pos
  have he := hv.1.origin
  obtain ⟨hn,ht⟩ := hh b rfl he r
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have hlo : 1/2 ≤ Real.sqrt G.det := by linarith only [hg]
  have hpos : 0 < Real.sqrt G.det := by linarith only [hlo]
  have hvalid (j : ℕ) (hj : j ≤ r.k) : Valid r j := by
    obtain ⟨Q,hQ,hk,hQ'⟩ := he.reference j
    have hu : (b.p.pre j).ref.D = b.p.a.D := by rw [hQ',hk,matrixKinetic_eq_heat]
    have hm := he.bounded j ((hj.trans r.prior).trans b.inside.le)
    have hpos := div_nonneg q.setup.bound (micro_pos he.start.hl he.start.hb b.p.i).le
    exact ⟨he.regular,hj,hu,⟨_,hpos,hm⟩,fun _ hs => r.field_symm he hj hs⟩
  have hq := hr b le_rfl hv r
  have hprof (j) (hj : j ≤ r.k) (t) (hx : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      0 < r.profile j t := lt_of_lt_of_le (by positivity) (hq j hj t hx).1
  have hcap (j) (hj : j ≤ r.k) (t) (hx : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      |TwoLoop.Physical.amplitude r j t| ≤ C/b.p.i.length := by
    rw [show C = |rates.height φ β J| * 64 from rfl,mul_div_assoc]
    exact raw_cap hv hj hx
  have hwide : matrixCube G (1/8) := fun i j => (hG i j).trans (by norm_num)
  have hn' : b.p.i.length = (b.p.i.length^(1/16:ℝ))^16 := by
    rw [← Real.rpow_mul_natCast hN'.le]; norm_num
  refine Pin.bulk_compare hN' hc hn' hu hn ha hpos hvalid hprof ?_ ?_
    (h₀ b le_rfl hv r hwide hlo) (h₁ b le_rfl hv r)
  · exact fun j hj t hx => hs (hcap j hj t hx) (hprof j hj t hx) (hq j hj t hx).2 hlo
  intro j hj t hx
  have hy := Ioo_subset_Icc_self hx
  have hq' := hprof j hj t hy
  obtain ⟨hw,hw'⟩ := ht j hj t hy
  have hru : TwoLoop.Quadrature.Rule G (radiusTime t) b.p.i.length⁻¹ :=
    ⟨hpos,hG,hsym,Mass.pos t,by positivity,by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hN,hw⟩
  have hd := Pin.density_coarse (r.inputs he hj hy) (r.stationary he d.moving hj hy)
    (even_covariance he hj hy) (hvalid _ hj) hy ha hq' hru hw'
  exact (density_rate (a:=TwoLoop.Physical.amplitude r j t) hN' (Mass.pos t) hw' hlo hq' hd
    (hf b le_rfl hv r j hj t hy)).trans
      (hc' (hcap j hj t hy) (hq j hj t hy).2 (hp b rfl hv r j hj t hy))

end Critical.Shield.Method
