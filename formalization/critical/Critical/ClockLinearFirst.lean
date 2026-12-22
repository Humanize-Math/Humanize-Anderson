import Critical.ClockLinearPrep

/-! The initial test and all the jumps for the real third mode are inherited unchanged. -/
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



theorem PeelControl.linear_first (h : PeelControl W φ q m L B J rates e) (hb : 0 < B)
    (d : Family m) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → b.p.i.length ≤ 2*N →
      ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        256 ≤ C → 2*(|rates.L| *(2*Real.pi)^2) ≤ C → capAmount rates φ β J ≤ C/2*p.ω →
        (∀ i j, G i j = G j i) → matrixCube G (1/32) → p.ω ≤ 1 →
        JointSources p → ∀ j ≤ r.k, ∀ t ∈ Ioo (r.logRadius j) (r.logRadius (j+1)), t < p.u →
          Coefficient.Small r G j t (tiny N) ∧ Valid r j ∧ 0 < r.profile j t ∧
          ∀ k, |Stable.thirdValue r G k j t| ≤ 32*thirdPrice N C p.ω p.l p.u t+tiny N^200 := by
  have hh := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)
  filter_upwards [h.linear_coarse (scope:=scope) hb d,h.profile_uniform (scope:=scope) hb d,
    h.first_radius (scope:=scope) hb d hδ,h.switches (scope:=scope) hb d,
    hh.eventually (eventually_ge_atTop (2*q.setup.loss.K)),
    hh.eventually (eventually_ge_atTop (1000000:ℝ)),eventually_gt_atTop (0:ℝ)]
    with N hp hr hinit hjump hcount hc hN
  intro b hl hu hv C D K G r p hC hk hcap hs hG hw hf
  let c := N^(1/16:ℝ)
  have hc₀ : 1 ≤ c := by unfold c; linarith only [hc]
  have hn : N = c^16 := by unfold c;rw [← Real.rpow_mul_natCast hN.le];norm_num
  have hM' := hv.1.origin.start.low.trans hu
  have hf' := hp b hl hv p hcap hw hG hf
  have he := hv.1.origin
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
  obtain ⟨_,hb₂⟩ := mode_budget hc hn hC hcount'
  have hf₀ : 0 ≤ modeFee N := by unfold modeFee; positivity
  have hf₁ : 0 ≤ modeFloor N := by unfold modeFloor; positivity
  have hC₀ : 0 ≤ C := by linarith only [hC]
  have hh : Stable.Through r G (C/40) (modeFloor N) p.ω (modeFee N) :=
    ⟨p.cube,hf₁,by positivity,p.rate,hw,hf₀,hb₂,hvalid,hpos⟩
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have hjac : 1/2 ≤ Real.sqrt G.det := by linarith only [hg]
  have hstart := hinit b hl hu hv p hC hk hcap hs hG hf.2.1
  intro j hj t ht htu
  refine ⟨(hf' j hj t ht htu).small,hvalid _ hj,hpos _ hj t (Ioo_subset_Icc_self ht),?_⟩
  intro k
  exact Coefficient.first_pass hh k (by linarith only [hC]) (hstart k).2.2
    (fun j hj _ => (hjump b hl hv r j hj p.cube hs hjac).cubic k)
    hf' j hj t (Ioo_subset_Icc_self ht) htu.le

end Critical.Shield.Method
