import Critical.ClockBinarySquared

/-! The binary generator is a consequence of two triangle projections on a retained arc. -/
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



theorem PeelControl.slot_sources (h : PeelControl W φ q m L B J rates e) (hb : 0 < B)
    (d : Family m) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      N ≤ b.p.i.length → b.p.i.length ≤ 2*N →
      ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {C D K : ℝ} {G : KineticMatrix} {r : b.Retained} (p : Trim r G κ C D N K δ),
        256 ≤ C → 2*(|rates.L| *(2*Real.pi)^2) ≤ C → capAmount rates φ β J ≤ C/2*p.ω →
        b.p.a.ω = matrixSymbol G → (∀ i j, G i j = G j i) → matrixCube G (1/32) → p.ω ≤ 1 →
        SlotSources p → LocalSources p := by
  obtain ⟨A,hA,hpair⟩ := projected_pair (scope:=scope) h hb d
  obtain ⟨X,hX⟩ := eventually_atTop.mp (hpair.and
    (balance_clock (scope:=scope) (W:=W) (φ:=φ) (L:=L+1) (B:=B) q.setup.beta))
  filter_upwards [h.slot_control (scope:=scope) hb d hδ,h.joint_sources (scope:=scope) hb d hδ,
    squared_cost hA hδ,h.profile_uniform (scope:=scope) hb d,
    eventually_ge_atTop X] with N hctrl hgen hsq hprof hX'
  intro b hl hu hv C D K G r p hC hk hcap ha hs hG hw hf
  have he := hv.1.origin
  have hh := hctrl b hl hu (he.start.low.trans hu) hv p hC hk hcap ha hs hG hw hf
  apply hgen b hl hu hv p hC hk hcap ha hs hG hw
  obtain ⟨hpair,hclock⟩ := hX _ (hX'.trans hl)
  have hω : 1 ≤ C*p.ω := by
    unfold capAmount at hcap
    linarith only [hcap,abs_nonneg (rates.height φ β J)]
  refine ⟨hf.1,hf.2.1,?_⟩
  intro j hj t ht htu
  have hx := Ioo_subset_Icc_self ht
  have hx₀ := hf.2.2 _ hj t ht htu
  refine ⟨hx₀.three,?_,hx₀.four⟩
  have hi := r.inputs he hj hx
  have hsta := r.stationary he d.moving hj hx
  have hy := (hprof b hl hv r _ hj t hx).1
  have hpos : 0 < r.profile j t := lt_of_lt_of_le (by have := b.p.i.length_pos; positivity) hy
  have hz : 0 ≤ Mean.pairCost μ₀ (r.field j t) t := by
    have hu := (Pin.scalar hi hsta p.cube 0)
    exact (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans hu
  obtain ⟨hτ,hR⟩ := hsq (u:=p.u) hl p.unit p.rate hw hω hf.2.1 ((r.before hj).trans hx.1) hy hz
    (hpair b rfl hv r j hj t hx) (((hclock b rfl he r).2 j hj t hx).1)
  have hvalid : Valid r j := by
    obtain ⟨Q,hQ,hk,hQ'⟩ := he.reference j
    have hu : (b.p.pre j).ref.D = b.p.a.D := by rw [hQ',hk,matrixKinetic_eq_heat]
    have hm := he.bounded j ((hj.trans r.prior).trans b.inside.le)
    have hpos := div_nonneg q.setup.bound (micro_pos he.start.hl he.start.hb b.p.i).le
    exact ⟨he.regular,hj,hu,⟨_,hpos,hm⟩,fun _ hs => r.field_symm he hj hs⟩
  have h₁ := (OffBall.Source.interval m r hj hx).2.trans
    (b.p.r.unit _ ((hj.trans r.prior).trans_lt b.inside))
  exact Diagonal.price_binary hi hsta hpos ha p.cube hvalid hx (real_field he hj hx)
    (even_covariance he hj hx) h₁ hτ hR (hh j hj t hx htu.le)

end Critical.Shield.Method
