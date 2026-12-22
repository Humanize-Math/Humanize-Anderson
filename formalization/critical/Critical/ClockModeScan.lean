import Critical.ClockModeGenerator
import Critical.ClockAxisTests

/-! From microscopic seeds and instantaneous generator bounds to the three spectral profiles. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force
open OffBall.Source.Scan

variable {scope : Course (Space Ω) m → Prop}

variable {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
local notation "μ₀" => (law P : Measure (Space Ω))

open TwoLoop.Physical.Projection
variable {b : Visit (law P : Measure (Space Ω)) scope}

open TwoLoop.Physical TwoLoop.Return.Difference
variable {r : b.Retained} {j : ℕ} {t : ℝ}

variable {N c : ℝ}

open TwoLoop.Quadrature TwoLoop.Physical.Backward


def modeFloor (N : ℝ) := (1/(8*N))^(5/4:ℝ)
def modeFee (N : ℝ) := 1/N^4

theorem mode_budget {k C : ℝ} (hc : 1000000 ≤ c) (hn : N = c^16)
    (hC : 256 ≤ C) (hk : k ≤ c^18) :
    k * modeFee N ≤ C/1600/2*(1/c^23) ∧ k * modeFee N ≤ C/40/2*modeFloor N := by
  have hc' : 1 ≤ c := by linarith only [hc]
  have hp := zero_lt_one.trans_le hc'
  have he : 1/c^23 ≤ modeFloor N := by
    have hh : 1/c^18 ≤ 1/(8*N) := by
      rw [hn]
      apply one_div_le_one_div_of_le (by positivity)
      rw [show c^18 = c^2*c^16 by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [hc]) (by positivity)
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hh (by norm_num : (0:ℝ) ≤ 5/4))
    rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow]
    apply one_div_le_one_div_of_le (by positivity)
    rw [← Real.rpow_natCast_mul hp.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hc' (by norm_num)
  have hh : k*modeFee N ≤ C/1600/2*(1/c^23) := by
    unfold modeFee
    rw [hn]
    refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_
    have ht : 16 ≤ c^23 :=
      (show 16 ≤ c by linarith only [hc]).trans (le_self_pow₀ hc' (by decide))
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 0 ≤ c^41 by positivity, mul_le_mul_of_nonneg_right ht (show 0 ≤ c^41 by positivity),
      mul_le_mul_of_nonneg_right hC (show 0 ≤ c^64 by positivity)]
  exact ⟨hh,hh.trans (mul_le_mul (by linarith only [hC]) he (by positivity) (by linarith only [hC]))⟩

def LocalSources {C D K δ : ℝ} {G : KineticMatrix} (p : Trim r G κ C D N K δ) : Prop :=
  p.u ≤ r.logRadius (r.k+1) ∧
  Stable.PairInput r G C (N^(1/16:ℝ)) p.ω p.l p.u (modeFee N) ∧
  Stable.ThirdInput r G C (modeFloor N) p.ω p.l p.u (modeFee N)

theorem PeelControl.sources (h : PeelControl W φ q m L B J rates e) (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → b.p.i.length ≤ 2*N → N ≤ b.p.N → b.p.N ≤ 2*N →
      ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K δ : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        256 ≤ C → 2*(|rates.L| *(2*Real.pi)^2) ≤ C → p.ω ≤ 1 →
        (∀ i j, G i j = G j i) → matrixCube G (1/32) →
        LocalSources p → FourierProfiles p := by
  have hh := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)
  filter_upwards [h.directional_length (scope:=scope) d,h.profile_uniform (scope:=scope) hb d,
    spectrum_time q.setup.beta,eventually_gt_atTop (0:ℝ),
    hh.eventually (eventually_ge_atTop (2*q.setup.loss.K))] with N hp hr ht hN hcount
  obtain ⟨c,hc,hn,_,hd⟩ := hp
  intro b hl hu hM hM' hv C D K δ G r p hC hk hw hs hG hf
  have he := hv.1.origin
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have hc' : 8 ≤ C := by linarith only [hC]
  have hc₀ : 1 ≤ c := by linarith only [hc]
  have hroot : N^(1/16:ℝ) = c := by
    rw [hn,← Real.rpow_natCast_mul (zero_le_one.trans hc₀)]
    norm_num
  change 2*q.setup.loss.K ≤ N^(1/16:ℝ) at hcount
  rw [hroot] at hcount
  have hjac : 1/2 ≤ Real.sqrt G.det := by linarith only [hg]
  have hjac' : Real.sqrt G.det ≤ 2 := by linarith only [hg]
  have hcpos := zero_lt_one.trans_le hc₀
  have hcount' : (r.k:ℝ) ≤ c^18 := by
    have hh : (r.k:ℝ) ≤ b.p.r.k := Nat.cast_le.mpr (r.prior.trans b.inside.le)
    refine hh.trans (b.p.r.count.trans ?_)
    calc
      _ ≤ q.setup.loss.K*(2*N) :=
        mul_le_mul_of_nonneg_left hM' q.setup.loss.pos.le
      _ = 2*q.setup.loss.K*N := by ring
      _ ≤ c*N := mul_le_mul_of_nonneg_right hcount hN.le
      _ ≤ c^18 := by
        rw [hn,← pow_succ']
        exact pow_le_pow_right₀ hc₀ (by decide)
  have hvalid : ∀ j ≤ r.k, Valid r j := by
    intro j hj
    obtain ⟨Q,hQ,hk,ha⟩ := he.reference j
    have hu : (b.p.pre j).ref.D = b.p.a.D := by rw [ha,hk,matrixKinetic_eq_heat]
    have hm := he.bounded j ((hj.trans r.prior).trans b.inside.le)
    have hpos := div_nonneg q.setup.bound (micro_pos he.start.hl he.start.hb b.p.i).le
    exact ⟨he.regular,hj,hu,⟨_,hpos,hm⟩,fun _ hs => r.field_symm he hj hs⟩
  have hpos : ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
      0 < r.profile j t := fun j hj t hx =>
    lt_of_lt_of_le (by have := hN.trans_le hl; positivity) (hr b hl hv r j hj t hx).1
  obtain ⟨hb₁,hb₂⟩ := mode_budget hc hn hC hcount'
  have hf₀ : 0 ≤ modeFee N := by unfold modeFee; positivity
  have hf₁ : 0 ≤ modeFloor N := by unfold modeFloor; positivity
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hs₁ : Stable.Through r G (C/1600) (1/c^23) p.ω (modeFee N) :=
    ⟨p.cube,by positivity,by positivity,p.rate,hw,hf₀,hb₁,hvalid,hpos⟩
  have hs₂ : Stable.Through r G (C/40) (modeFloor N) p.ω (modeFee N) :=
    ⟨p.cube,hf₁,by positivity,p.rate,hw,hf₀,hb₂,hvalid,hpos⟩
  obtain ⟨hu₀,hpair,hthird⟩ := hf
  rw [hroot] at hpair
  refine ⟨hu₀,?_⟩
  intro j hj t hx hxx
  obtain ⟨hy,hy'⟩ := hr b hl hv r _ hj t hx
  obtain ⟨hb₀,hb₁,hb₂⟩ := running_bounds hN hl hu hc' hk hjac hjac' hy hy'
  have hb' := power_ranges hc₀ hn (control_power p.ctrl p.unit p.reserve hc₀ hn) hb₁ hb₂
  have hfloor : modeFloor N ≤ (TwoLoop.Physical.B r j G t)^(5/4:ℝ) := by
    apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
    have hh := hN.trans_le hl
    rw [TwoLoop.Physical.B,div_le_div_iff₀ (by positivity) p.jacobian]
    have hs := (div_le_iff₀ hh).mp hy
    have hl' : 0 < r.profile j t := hpos j hj t hx
    have hz := mul_le_mul_of_nonneg_right hu hl'.le
    linarith only [hs,hz,hjac']
  have hu' := spectrum_at (ht hn) hM hj hx
  have ht₁ := hu'.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ hc₀))
  have hcov := Stable.PairInput.bounds hs₁ hpair hj hx hxx.2 ht₁ hcpos hC₀ hb₀ hb'.2 hc₀
  refine ⟨Stable.ThirdInput.bounds hs₂ hthird hj hx hxx.2 hfloor,
    hcov.axis p.cube hs hc hC p.rate hu' hb₀ hb'.1 hb'.2
      (shift_size (even_mode he hj hx) (hd b hl hv r j hj t hx)),?_⟩
  rw [hroot]
  exact hcov.zero

end Critical.Shield.Method
