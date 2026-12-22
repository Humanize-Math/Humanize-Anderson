import Critical.ClockQuarticCost

/-! The disconnected one-slot contraction estimate on a genuine retained trajectory. -/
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




private theorem quartic_floor {o u : ℝ} (hn : 1 ≤ N) (hm : 1000000000000*tiny N ≤ 1/2)
    (ht : radiusTime t*2 ≤ N⁻¹^4) :
    radiusTime t ≤ Quartic.reserve N o u t := by
  have hp := zero_lt_one.trans_le hn
  have hh := tiny_pos hp
  rw [← tiny_512 hp,← pow_mul] at ht
  have hs := pow_le_pow_of_le_one hh.le (tiny_small hn) (by decide : 737 ≤ 512*4)
  unfold Quartic.reserve
  linarith only [ht,hs,mul_le_mul_of_nonneg_right hm (pow_nonneg hh.le 736),
    pow_nonneg hh.le 736,Real.exp_pos (-(t-o)),Real.exp_pos (-(u-t))]

theorem PeelControl.mean_contraction (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m) :
    ∀ᶠ N in atTop, ∀ b : Visit (law P : Measure (Space Ω)) scope,
      b.p.i.length = N → ObservedRecord W φ q m L B J rates b.p b.j →
      ∀ {G : KineticMatrix}, b.p.a.ω = matrixSymbol G → (∀ i j, G i j = G j i) →
        matrixCube G (1/32) → ∀ r : b.Retained, ∀ {u : ℝ}, u ≤ r.logRadius (r.k+1) →
          ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)), t ≤ u →
            PairSize G t (meanError r G j t) (22000*Quartic.reserve N (r.logRadius 0) u t) := by
  filter_upwards [h.pinned_mass (scope:=scope) hb d,h.quartic_jump (scope:=scope) d,
    h.quartic_rate (scope:=scope) hb d,h.directional_length (scope:=scope) d,
    balance_clock (scope:=scope) (W:=W) (φ:=φ) (L:=L+1) (B:=B) q.setup.beta,
    eventually_ge_atTop (1:ℝ),tiny_margins 1000000000000] with N hp hjump hr hd hh hN hsmall
  intro b hl hv G ha hsym hG r u hu j hj t ht htu
  subst N
  have hN' := b.p.i.length_pos
  have he := hv.1.origin
  obtain ⟨hn,hw⟩ := hh b rfl he r
  obtain ⟨c,hc,hn',_,hdir⟩ := hd
  have hroot : b.p.i.length^(1/16:ℝ) = c := by
    have hc' : 0 < c := by linarith only [hc]
    rw [hn',← Real.rpow_natCast_mul hc'.le]
    norm_num
  rw [hroot,← (floor_bounds hc hn').1] at hn
  have hvalid (j : ℕ) (hj : j ≤ r.k) : Valid r j := by
    obtain ⟨Q,hQ,hk,hQ'⟩ := he.reference j
    have hu : (b.p.pre j).ref.D = b.p.a.D := by rw [hQ',hk,matrixKinetic_eq_heat]
    have hm := he.bounded j ((hj.trans r.prior).trans b.inside.le)
    have hpos := div_nonneg q.setup.bound (micro_pos he.start.hl he.start.hb b.p.i).le
    exact ⟨he.regular,hj,hu,⟨_,hpos,hm⟩,fun _ hs => r.field_symm he hj hs⟩
  have hwide : matrixCube G (1/8) := fun i j => (hG i j).trans (by norm_num)
  have h₀ := hr b rfl hv r 0 (Nat.zero_le _) _ (left_mem_Icc.mpr (r.ordered 0 (Nat.zero_le _))) hwide
  have h₁ := hp b rfl hv ha hsym hG r hu j hj t ht htu
  have h₂ := shift_size (even_mode he hj ht) (hdir b le_rfl hv r j hj t ht)
  have h₃ := (shift_square hc).1
  obtain ⟨ht₀,ht₁⟩ := hw _ hj t ht
  have h₄ := quartic_floor (o:=r.logRadius 0) (u:=u) hN hsmall ht₀
  refine Quartic.mean_cost hwide ((Mass.pos _).le.trans h₄) ?_
  intro k
  have hx := Quartic.state_compare hN' hwide k hvalid hn (h₀ k).1
    (fun j hj => hjump b rfl hv r _ hj hwide k)
    (fun j hj s hs => (hr b rfl hv r _ hj s (Ioo_subset_Icc_self hs) hwide k).2)
    u _ hj t ht htu
  exact Quartic.edge ha hwide (ht₁.trans (inv_le_one_of_one_le₀ hN)) h₄
    (by unfold Quartic.reserve; linarith only [h₁])
    (fun i l => (h₂ i l).trans (h₃.trans (by norm_num))) k
    (by unfold Quartic.reserve; linarith only [hx])

end Critical.Shield.Method
