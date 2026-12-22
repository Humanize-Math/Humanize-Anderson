import Critical.OrdinaryGronwall

/-! The projected first cumulant is uniformly of order N⁻¹ through
the retained cut, including either side of every earlier switch. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance ordinaryFirstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Ordinary
open Mean.PairPath OffBall.Source.Boot WickPrefix


open MeanPath

theorem first_bound (h : PeelControl W φ q m L B J rates e) (hb : 0 < B) (d : Family m) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, ∀ j ≤ b.j, ∀ t ∈ b.p.r.arc j,
        t ≤ r.logRadius (r.k+1) → MeanPath.value b.p P j t ≤ C/N := by
  let A := rates.height φ β J
  let M := capConstant A
  have hM : 0 ≤ M := (cap_pos A).le
  have he : (truncated e).z ≤ 1 := min_le_right _ _
  obtain ⟨D,hD,hp⟩ := pair_estimate (scope:=scope) h hb d
  obtain ⟨K,C,U,hK,hC,hU,hu⟩ := smooth_order W φ m L B J d.profiles d.moving he
  refine ⟨orderFactor C D M q.setup.loss.K U,
    orderFactor_nonneg hC hD hM q.setup.loss.pos.le hU,?_⟩
  filter_upwards [hp,hu,upto (scope:=scope) h hK,eventually_ge_atTop (1:ℝ),
    tiny_margins (2*C),tiny_margins U] with N hp hu h₁ hn hm hε
  intro b ha hv r i hi y hy hcut
  subst N
  have hs {i} (hi : i ≤ b.j) : priorSafe b.p P i := fun l hl => hv.2.1 l (hl.trans_le hi)
  have hk := hi.trans_lt b.inside
  have ht := tiny_pos b.p.i.length_pos
  have ho : U / b.p.i.length ≤ tiny b.p.i.length^505 := by
    rw [div_eq_mul_inv,← tiny_512 b.p.i.length_pos]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le (tiny_small hn)
      (by decide : 505+1 ≤ 512)) hU).trans ?_
    rw [pow_succ,mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (hε.trans (by norm_num))
  have sharp (l s) (h : Before b.p i y l s) : OrderSmooth b.p P l s C U := by
    have h₀ := h.1.trans hi
    exact hu b.p rfl hv.1 l (h₀.trans_lt b.inside) s h.2.1 (hs h₀)
      (h₁ b rfl hv l h₀ s h.2.1)
  have hh : OrderBounds b.p P i y C D M U := by
    refine ⟨?_,sharp,?_,?_⟩
    · intro l s h
      exact ⟨(sharp l s h).1,fun F hF hf =>
        ((sharp l s h).2 F hF hf).trans (add_le_add ho le_rfl)⟩
    · intro l s h
      have h₀ := h.1.trans hi
      have ha := facts hv.1 d.moving (h₀.trans_lt b.inside) (hs h₀) h.2.1
      exact ⟨(abs_nonneg _).trans ha.1.ge,cap_bound hv.1 d.moving
        (h₀.trans_lt b.inside) (hs h₀) h.2.1 (near hv h₀ h.2.1)⟩
    · exact fun l s h => hp b rfl hv r l (h.1.trans hi) s h.2.1 (h.2.2.trans hcut)
  exact order_gronwall hh hy hn hC hD hM q.setup.loss.pos.le hU
    (lifespan hv.1 hk (hs hi) hy) hm

theorem face_le_cut (_hj : j ≤ r.k) (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    t ≤ r.logRadius (r.k+1) := by
  refine ht.2.trans ?_
  rw [r.log_last,Visit.Retained.logRadius]
  split
  next hh =>
    exact Real.log_le_log (Real.sqrt_pos.mpr (b.p.r.pos _))
      (Real.sqrt_le_sqrt ((b.p.r.increasing hh (r.prior.trans b.inside.le)).trans r.start))
  · exact le_rfl

end Ordinary
end Critical.Shield.Method
