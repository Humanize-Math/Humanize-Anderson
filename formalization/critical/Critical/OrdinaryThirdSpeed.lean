import Critical.OrdinaryFullPair
import Critical.ClockTimeInside

/-! The hierarchy supplies a uniform third-order source of order N⁻².
At a switch use each adjacent interval with its own physical field. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology ShortTest ShortAt Set
open scoped FixedMass NNReal InnerProductSpace
local instance ordinarySpeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem third_payment {C M a b c d : ℝ} (hn : 1 ≤ N) (hc : 0 ≤ C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ c)
    (h₁ : a ≤ tiny N^494) (h₂ : b ≤ M/N)
    (h₃ : c ≤ tiny N^1006) (h₄ : d ≤ tiny N^1262) :
    C*(d+4*(a*c+b^2)) ≤ C*(1+4*(1+M^2))*tiny N^1024 := by
  have hp := zero_lt_one.trans_le hn
  have hh (i : ℕ) (hi : 1024 ≤ i) :=
    pow_le_pow_of_le_one (tiny_pos hp).le (tiny_small hn) hi
  have hv : a*c ≤ tiny N^1024 :=
    (mul_le_mul h₁ h₃ hd (ha.trans h₁)).trans (by rw [← pow_add]; exact hh _ (by decide))
  have hs : b^2 ≤ M^2*tiny N^1024 := by
    refine (pow_le_pow_left₀ hb h₂ 2).trans_eq ?_
    rw [div_eq_mul_inv,mul_pow,← tiny_512 hp,← pow_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add (h₄.trans (hh _ (by decide)))
    (mul_le_mul_of_nonneg_left (add_le_add hv hs) (by norm_num : (0:ℝ) ≤ 4))) hc).trans_eq ?_
  ring

theorem third_speed (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ r : b.Retained, (full b).Speed tripleOrder (r.logRadius (r.k+1)) (C*tiny N^1024) := by
  obtain ⟨A,hA,hp⟩ := pair_size (scope:=scope) h hb d
  obtain ⟨C,hC,hc⟩ := third_source
  have he := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  refine ⟨C*(1+4*(1+A^2)),by positivity,?_⟩
  filter_upwards [hp,Angular.slot_powers (scope:=scope) h hb d,eventually_ge_atTop (1:ℝ),
    he.eventually (eventually_ge_atTop (2*Real.pi))] with N hp hw hn hπ
  intro b ha hv r i hi x hx hxe
  subst N
  have ho := hv.1.origin
  have hl := scan_arc (b:=b) hi hx
  obtain ⟨hr,ht⟩ := Vary.Gauge.inside_arc r (hi.trans_lt b.inside) hl hxe
  have hh := hw b rfl hv r i hr x ht
  have hm := hp b rfl hv r i hr x ht
  have hf : (full b).field i x = r.field i x :=
    (track_field (full b) ho hi hx).symm.trans (retained_field ho r hr ht)
  obtain ⟨_,hG,_,hG'⟩ := ho.reference i
  obtain ⟨he,hπ'⟩ := (full b).small_radii ho hπ hi hx
  have hu := (full b).mean_regular ho d.moving hi hx
  refine (hc hG hG' he hπ' hu.input hu.real hu.field).trans ?_
  rw [hf]
  exact third_payment hn hC (raw_nonneg (n:=1) _ _) (raw_nonneg (n:=2) _ _)
    (raw_nonneg (n:=3) _ _) hh.first hm hh.third hh.fourth

end Ordinary
end Critical.Shield.Method
