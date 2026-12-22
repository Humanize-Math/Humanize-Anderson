import Critical.ClockProfileBackwardInterior

/-! Only the cubic and the two projections of the covariance enter the retained scalar comparison. -/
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


open TwoLoop.Physical.Projection
variable {b : Visit (law P : Measure (Space Ω)) scope}


open TwoLoop.Physical TwoLoop.Return.Difference
variable {r : b.Retained} {j : ℕ} {t : ℝ}



variable {N c : ℝ}


theorem PeelControl.contracts (h : PeelControl W φ q m L B J rates e) (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → b.p.i.length ≤ 2*N → N ≤ b.p.N → b.p.N ≤ 2*N →
      ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {i C D K δ : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G i C D N K δ),
        i ≤ 1 → 256 ≤ C → 2*(|rates.L| *(2*Real.pi)^2) ≤ C → p.ω ≤ 1 →
        b.p.a.ω = matrixSymbol G → (∀ i j, G i j = G j i) → matrixCube G (1/32) →
        capAmount rates φ β J ≤ C/2*p.ω → TwoLoop.Physical.Backward.Interior p →
        p.Contracts := by
  have hh := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)
  filter_upwards [h.directional_length (scope:=scope) d,h.profile_uniform (scope:=scope) hb d,
    h.jump_pay (scope:=scope) d,h.zero_budget (scope:=scope) d,eventually_gt_atTop (0:ℝ),
    hh.eventually (eventually_ge_atTop (capAmount rates φ β J)),
    hh.eventually (eventually_ge_atTop (2*q.setup.loss.K))] with N hp hr hjump hz hN hcap hcount
  obtain ⟨c,hc,hn,ht,hd⟩ := hp
  intro b hl hu hM hM' hv i C D K δ G r p hi hC hk hw ha hs hG hω hf
  have he := hv.1.origin
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have hc' : 8 ≤ C := by linarith only [hC]
  have hc₀ : 1 ≤ c := by linarith only [hc]
  have hroot : N^(1/16:ℝ) = c := by
    rw [hn,← Real.rpow_natCast_mul (zero_le_one.trans hc₀)]
    norm_num
  change capAmount rates φ β J ≤ N^(1/16:ℝ) at hcap
  change 2*q.setup.loss.K ≤ N^(1/16:ℝ) at hcount
  rw [hroot] at hcap hcount
  refine TwoLoop.Physical.Backward.Ready.contracts p ?_ hf
  rw [hroot]
  have hjac : 1/2 ≤ Real.sqrt G.det := by linarith only [hg]
  have hjac' : Real.sqrt G.det ≤ 2 := by linarith only [hg]
  refine ⟨hc,hn,hC,p.rate,hw,p.ctrl.positive,hi,p.jacobian,p.cube,ha,hs,?_,?_,?_,?_,
    fun _ hj _ hx => bounded_time ht hM hj hx,
    fun _ hj _ hx => even_mode he hj hx,hd b hl hv r,
    fun _ hj _ hx => trace_size p.jacobian p.cube (hd b hl hv r _ hj _ hx) he hj hx,
    hjump b hl hv r p.cube hjac,hz b hl hv r⟩
  · have hh : (r.k:ℝ) ≤ b.p.r.k := Nat.cast_le.mpr (r.prior.trans b.inside.le)
    refine hh.trans (b.p.r.count.trans ?_)
    calc
      _ ≤ q.setup.loss.K*(2*N) :=
        mul_le_mul_of_nonneg_left hM' q.setup.loss.pos.le
      _ = 2*q.setup.loss.K*N := by ring
      _ ≤ c*N := mul_le_mul_of_nonneg_right hcount hN.le
      _ ≤ c^18 := by
        rw [hn,← pow_succ']
        exact pow_le_pow_right₀ hc₀ (by decide)
  · intro j hj
    obtain ⟨Q,hQ,hk,ha⟩ := he.reference j
    have hu : (b.p.pre j).ref.D = b.p.a.D := by rw [ha,hk,matrixKinetic_eq_heat]
    have hm := he.bounded j ((hj.trans r.prior).trans b.inside.le)
    have hpos := div_nonneg q.setup.bound (micro_pos he.start.hl he.start.hb b.p.i).le
    exact ⟨he.regular,hj,hu,⟨_,hpos,hm⟩,fun _ hs => r.field_symm he hj hs⟩
  · intro j hj t hx
    obtain ⟨hy,hy'⟩ := hr b hl hv r _ hj t hx
    obtain ⟨hb₀,hb₁,hb₂⟩ := running_bounds hN hl hu hc' hk hjac hjac' hy hy'
    exact ⟨hb₀,power_ranges hc₀ hn (control_power p.ctrl p.unit p.reserve hc₀ hn) hb₁ hb₂⟩
  · intro j hj t hx
    have hh := alpha_cap hv hj hx ha (hr b hl hv r j hj t hx).1 p.jacobian hjac'
    exact ⟨by linarith only [hh,hcap],hh.trans hω⟩

end Critical.Shield.Method
