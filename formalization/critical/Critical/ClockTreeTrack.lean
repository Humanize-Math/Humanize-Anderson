import Critical.ClockTreeVelocity

/-! Propagation of the third cumulant remainder on the complete masked trajectory. -/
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

theorem initial_charge {K : ℝ} (hn : 1 ≤ N) :
    tiny N^1006 + 6*(K/N)^2 ≤ (1+6*K^2)*tiny N^1005 := by
  have hp := zero_lt_one.trans_le hn
  have hd := tiny_pos hp
  rw [div_eq_mul_inv,← tiny_512 hp,mul_pow,← pow_mul]
  linarith only [pow_le_pow_of_le_one hd.le (tiny_small hn) (show 1005 ≤ 1006 by decide),
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hd.le (tiny_small hn)
      (show 1005 ≤ 512*2 by decide)) (sq_nonneg K)]

theorem move_charge {K C D s : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C) (hn : 1 ≤ N) :
    (D*(6*tiny N^1262+4*tiny N^1005*Real.exp (-(t-s)))+
      12*(K/N)*(C*tiny N^988))*scaling 3 t ≤
      envelope ((6*D+12*C*K)*tiny N^1262) (4*D*tiny N^1005*Real.exp s) t := by
  have hp := zero_lt_one.trans_le hn
  have hd := tiny_pos hp
  have h₀ : Real.exp (-(t-s))*scaling 3 t = Real.exp s*Real.exp t := by
    change Real.exp (-(t-s))*Real.exp t^2 = _
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    push_cast; ring_nf
  have he : N⁻¹*tiny N^988 ≤ tiny N^1262 := by
    rw [← tiny_512 hp,← pow_add]
    exact pow_le_pow_of_le_one hd.le (tiny_small hn) (by decide)
  rw [Tree.envelope,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right he
    (mul_nonneg (mul_nonneg hK hC) (scaling_pos 3 t).le),
    congrArg (fun y => D*tiny N^1005*y) h₀]

local notation "K₀" => (|rates.L| *(2*Real.pi)^2)

theorem observed_track (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ (r : b.Retained) (z : Record.Box), b.p.a = HeatVectors.a z →
      Track μ₀ z (fun j => r.field j ∘ r.restrictArc j)
        (fun j => r.velocity j ∘ r.restrictArc j) r.logRadius r.k
        ((1+6*K₀^2)*tiny N^1005) (C*tiny N^1262)
        (D*tiny N^1005*Real.exp (r.logRadius 0)) ((1+12*K₀)*tiny N^2048) := by
  have hk : 0 ≤ K₀ := by positivity
  obtain ⟨C,D,hC,hD,hv⟩ := velocity (P:=P)
  have hs := Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop (show 0 < β/2 from half_pos q.setup.beta))
  refine ⟨6*D+12*C*K₀,4*D,by positivity,by positivity,?_⟩
  filter_upwards [slot_powers (scope:=scope) h hb d,h.profile_uniform (scope:=scope) hb d,
    hs.eventually (eventually_ge_atTop (2*Real.pi)),
    h.cubic_jump (scope:=scope) d (le_refl 2) (by decide),
    h.cubic_jump (scope:=scope) d (by decide : 2 ≤ 3) (by decide),
    eventually_ge_atTop (1:ℝ)] with N hu he hπ h₂ h₃ hN
  intro b hlen ht r z hz
  subst N
  have hw := hu b rfl ht r
  have hq := he b le_rfl ht r
  have ho := ht.1.origin
  have hl {j : ℕ} (hj : j ≤ r.k) {t : ℝ} (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :=
    r.small_radii ho hπ hj ht
  have hp' := tiny_pos b.p.i.length_pos
  have hj {j : ℕ} (hj : j ≤ r.k) {t : ℝ} (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      Inputs (r.field j t) (r.velocity j t) (HeatVectors.a z) t := by
    rw [← hz]; exact r.inputs ho hj ht
  have hq' {j : ℕ} (hj : j ≤ r.k) {t : ℝ} (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      PairHeat.charge μ₀ (r.field j t) ≤ K₀ :=
    (hq j hj t ht).2.trans (div_le_self hk hN)
  refine ⟨fun j he => r.actual_segment ho he,r.ordered,?_,?_,?_,?_⟩
  · exact ⟨by positivity,by positivity,by positivity⟩
  · have hx := left_mem_Icc.mpr (r.ordered 0 (Nat.zero_le _))
    rw [Function.comp_apply,Visit.Retained.restrictArc,fixTime_same hx]
    have hi := hj (Nat.zero_le _) hx
    have hc := (cost_raw tripleOrder (hi.tensor_cont μ₀)
      (station (r.stationary ho d.moving (Nat.zero_le _) hx)) _).trans
      (hw 0 (Nat.zero_le _) _ hx).third
    exact (Tree.initial hi (Real.exp_le_one_iff.mp (hl (Nat.zero_le _) hx).1)
      (hq 0 (Nat.zero_le _) _ hx).2 hc).trans
        (mul_le_mul_of_nonneg_right (initial_charge hN) (scaling_pos _ _).le)
  · intro j hje t hx
    have hh := Ioo_subset_Icc_self hx
    obtain ⟨h₁,h₂⟩ := hl hje hh
    have hi := hj hje hh
    have hr := real_field ho hje hh
    have hsta := r.stationary ho d.moving hje hh
    obtain ⟨hp',hc⟩ := hv hN ((r.before hje).trans hh.1) h₁ h₂ hi hr hsta (hw j hje _ hh)
    have hm := natural_size (A:=C*tiny b.p.i.length^988) (B:=K₀/b.p.i.length)
      (C:=D*(6*tiny b.p.i.length^1262+4*tiny b.p.i.length^1005*Real.exp (-(t-r.logRadius 0)))) (μ:=μ₀) (z:=z) (r.actual_segment ho hje) hx (Real.exp_le_one_iff.mp h₁)
    simp only [Function.comp_apply,Visit.Retained.restrictArc,fixTime_same hh] at hm ⊢
    exact (hm hi hr hsta (hq j hje _ hh).2 hp' hc).trans (move_charge hk hC hN)
  · intro j hje t
    have h₁ := r.incoming hje
    have h₀ := r.outgoing hje
    simp only [t,Function.comp_apply,Visit.Retained.restrictArc,fixTime_same h₁,fixTime_same h₀]
    exact Tree.jump (hj hje.le h₁) (hj hje h₀) (Real.exp_le_one_iff.mp (hl hje.le h₁).1)
      (hq' hje.le h₁) (hq' hje h₀) (h₂ b rfl ht r j hje) (h₃ b rfl ht r j hje)

end Angular
end Critical.Shield.Method


