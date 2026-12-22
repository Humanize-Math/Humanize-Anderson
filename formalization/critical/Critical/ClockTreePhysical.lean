import Critical.ClockTreeIntegrated

/-! Angular gain on every observed prefix of the actual trajectory. -/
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

namespace Angular
open Alarm.Mass.Force.Mean PairPath

open Tree



theorem price {A C D E : ℝ} (hE : 0 ≤ E) (hn : 1 ≤ N) :
    E*((tiny N)⁻¹*(C*tiny N^1262+D*tiny N^1005*A) + tiny N^2048) ≤
      E*(C+1)*tiny N^1261+E*D*tiny N^1004*A := by
  have hp := tiny_pos (zero_lt_one.trans_le hn)
  have he (n : ℕ) : (tiny N)⁻¹*tiny N^(n+1) = tiny N^n := by
    rw [pow_succ',← mul_assoc,inv_mul_cancel₀ hp.ne',one_mul]
  have h₁ : (tiny N)⁻¹*tiny N^1262 = tiny N^1261 := he _
  have h₂ : (tiny N)⁻¹*tiny N^1005 = tiny N^1004 := he _
  have h₃ := pow_le_pow_of_le_one hp.le (tiny_small hn) (show 1261 ≤ 2048 by decide)
  linarith only [mul_le_mul_of_nonneg_left h₃ hE,congrArg (fun y => E*C*y) h₁,
    congrArg (fun y => E*D*A*y) h₂]

local notation "K₀" => (|rates.L| *(2*Real.pi)^2)

theorem measured (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ (r : b.Retained) (z : Record.Box), b.p.a = HeatVectors.a z →
      ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
        Triple.Second t (Tree.delta μ₀ (r.field j t) z t t)
          ((C*tiny N^1261+D*tiny N^1004 * Real.exp (-(t-r.logRadius 0)))*(radiusTime t)^2) := by
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨D,C,A,a,γ,_,hC,_,ha,_,hp⟩ := Visit.Retained.slot_prices W φ m (L+1) B
    d.profiles hz (half_pos e.rate) (by decide : 0 < 3) (by decide : 3 ≤ 4)
  obtain ⟨U,b',hU,hb',ho⟩ := Triple.output_spread
  obtain ⟨E,hE,hh⟩ := Triple.second_price (lt_min ha hb') (add_nonneg hC hU)
  obtain ⟨L₁,L₂,h₁,h₂,hl⟩ := load (scope:=scope) h hb d
  have hs := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  refine ⟨E*(L₁+1),E*L₂,by positivity,by positivity,?_⟩
  filter_upwards [h.slot_windows (scope:=scope),hp,h.profile_uniform (scope:=scope) hb d,hl,
    hs.eventually (eventually_ge_atTop (2*Real.pi)),eventually_ge_atTop K₀,
    eventually_ge_atTop (1:ℝ)] with N hw hp hprof hl hπ hk hN
  intro b hlen hv r z hz j hj t ht
  subst N
  have hor := hv.1.origin
  obtain ⟨ht₁,hπ⟩ := r.small_radii hor hπ hj ht
  have hi := r.inputs hor hj ht
  have hcharge : PairHeat.charge μ₀ (r.field j t) ≤ 1 :=
      ((hprof b le_rfl hv r j hj t ht).2.trans ((div_le_one b.p.i.length_pos).mpr hk))
  have hsmall := Tree.scalar_size μ₀ hi (Real.exp_le_one_iff.mp ht₁) hcharge
  have hv₀ := (hp r hor rfl (hw b rfl hv r)).kernel j hj t ht
  have hbound := hh (Triple.delta_cont_at hi μ₀ z)
    (Triple.delta_spread hC hU hv₀ z (ho ht₁ hπ z) _ hsmall) (tiny_pos b.p.i.length_pos)
    (hl b rfl hv r z hz j hj t ht)
  intro i l
  exact (hbound i l).trans (mul_le_mul_of_nonneg_right (price hE hN) (sq_nonneg _))

end Angular
end Critical.Shield.Method

