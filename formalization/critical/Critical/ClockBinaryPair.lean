import Critical.ClockBinaryLocal

/-! Stability along the entire run for the two covariance channels. -/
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




theorem PeelControl.slot_control (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → b.p.i.length ≤ 2*N → b.p.N ≤ 2*N →
      ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        256 ≤ C → 2*(|rates.L| *(2*Real.pi)^2) ≤ C → capAmount rates φ β J ≤ C/2*p.ω →
        b.p.a.ω = matrixSymbol G → (∀ i j, G i j = G j i) → matrixCube G (1/32) → p.ω ≤ 1 →
        SlotSources p → ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)), t ≤ p.u →
          ∀ k, |Stable.pairValue r G k j t| ≤ thirdPrice N C p.ω p.l p.u t/200 ∧
            |Diagonal.along r G k j t| ≤ thirdPrice N C p.ω p.l p.u t/200 := by
  have hh := tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/16)
  filter_upwards [h.directional_length (scope:=scope) d,h.profile_uniform (scope:=scope) hb d,
    h.slot_source (scope:=scope) hb d, h.binary_birth (scope:=scope) hb d hδ,
    h.switches (scope:=scope) hb d,h.diagonal_jumps (scope:=scope) hb d,eventually_gt_atTop (0:ℝ),
    hh.eventually (eventually_ge_atTop (2*q.setup.loss.K))] with N hp hr hSource hBirth hSwitch hJump hN hcount
  obtain ⟨c,hc,hn,_,_⟩ := hp
  intro b hl hu hM' hv C D K G r p hC hk hcap ha hs hG hw hf
  have he := hv.1.origin
  have hg := abs_le.mp (TwoLoop.Return.det_control (by norm_num) le_rfl hG)
  have hc₀ : 1 ≤ c := by linarith only [hc]
  have hroot : N^(1/16:ℝ) = c := by
    rw [hn,← Real.rpow_natCast_mul (zero_le_one.trans hc₀)]
    norm_num
  change 2*q.setup.loss.K ≤ N^(1/16:ℝ) at hcount
  rw [hroot] at hcount
  have hjac : 1/2 ≤ Real.sqrt G.det := by linarith only [hg]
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
  have hC₀ := zero_le_one.trans p.unit
  have hh : Stable.Through r G (C/256000) (modeFloor N) p.ω (modeFee N) :=
    ⟨p.cube,by unfold modeFloor; positivity,by positivity,p.rate,hw,
      by unfold modeFee; positivity,pair_count hc hn hC hcount',hvalid,hpos⟩
  have hflow := hSource b hl hv p hcap hw ha hs hG hf
  intro j hj t ht htu k
  obtain ⟨h₁,h₂⟩ := hBirth b hl hu hv p hC hk hcap hs hG hf.2.1 k
  have h₃ : Stable.Control r (Stable.pairValue r G k) (Stable.pairCost r G k)
      (C/256000) (modeFloor N) p.ω p.l p.u (modeFee N) := by
    refine ⟨h₁,fun i hi _ => (hSwitch b hl hv r i hi p.cube hs hjac).pair k,?_⟩
    exact fun i hi t ht hu => (hflow i hi t ht hu (hvalid i hi)
      (hpos i hi t (Ioo_subset_Icc_self ht)) k).1
  have h₄ : Stable.Control r (Diagonal.along r G k) (Diagonal.cost r G k)
      (C/256000) (modeFloor N) p.ω p.l p.u (modeFee N) := by
    refine ⟨h₂,fun i hi _ => hJump b hl hv r i hi p.cube hjac k,?_⟩
    exact fun i hi t ht hu => (hflow i hi t ht hu (hvalid i hi)
      (hpos i hi t (Ioo_subset_Icc_self ht)) k).2
  rw [show thirdPrice N C p.ω p.l p.u t/200 =
    C/256000 * Stable.weight (modeFloor N) p.ω p.l p.u t by unfold thirdPrice; ring]
  exact ⟨(hh.pair k h₃).bound j hj ht htu,(Diagonal.run k hh h₄).bound j hj ht htu⟩

end Critical.Shield.Method
