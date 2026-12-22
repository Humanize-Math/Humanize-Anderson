import Critical.CapStopped
import Critical.RadialArc
import Critical.RadialBudget

/-! The stopped mesh satisfies the hypotheses of scalar cap growth,
with constants independent of the mesh and the terminal face. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialCtrlFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

variable {b : Visit (law P : Measure (Space Ω)) scope}


local notation "μ₀" => (law P : Measure (Space Ω))


namespace MeanPath

variable {i j : ℕ} {x y A g : ℝ}



private theorem force_bound {C : ℝ} (hC : 0 ≤ C) (hg : 0 < g) (hs : g ≤ 1)
    (ho : LowOrders a P j x g rates) :
    C * (loadAt (supply P) (courseField a j x) 2 x +
      (radiusTime x * loadAt (supply P) (courseField a j x) 1 x)^2) ≤
      C * (rates.L/2+1) * g^2 := by
  have he : g^(63/32:ℝ) ≤ g := by
    exact (Real.rpow_le_rpow_of_exponent_ge hg hs (by norm_num : (1:ℝ) ≤ 63/32)).trans_eq
      (Real.rpow_one _)
  rw [mul_assoc C,add_mul,one_mul,div_mul_eq_mul_div]
  have hn : 0 ≤ radiusTime x * loadAt (supply P) (courseField a j x) 1 x :=
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  exact mul_le_mul_of_nonneg_left (add_le_add ho.pair (pow_le_pow_left₀ hn (ho.first.trans he) 2)) hC

def radialPrice (m : Method q.setup) (P : ProbabilityMeasure Ω) (rates : Contact.Rates) : ℝ :=
  (arc_motion (m := m) (P := P)).choose * (rates.L/2+1)

theorem stopped (hm : m.Profiles) (hv : MovingProbes m)
    (h : PeelControl W φ q m L B J rates e) :
    ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
      AdmissibleRecord W φ q m L B J a →
      let g := coupling a.i.strength a.i.ε
      let A := rates.height φ β J * g^2
      ∀ j ≤ a.r.k, ∀ x ∈ a.r.arc j, nearCap a P A g j x → priorSafe a P j →
        Cap.Stopped a.r.logPoint (raw a P) j x (g^2) (radialPrice m P rates) (N⁻¹^2) := by
  obtain ⟨hC,hd⟩ := (arc_motion (m := m) (P := P)).choose_spec
  have hl := zero_le_one.trans rates.large
  have hc' : 0 ≤ radialPrice m P rates :=
    mul_nonneg hC (add_nonneg (div_nonneg hl (by norm_num)) zero_le_one)
  filter_upwards [coupling_small q,h 1 zero_lt_one,post_scalar W φ m (L+1) B hm,
    eventually_ge_atTop (1:ℝ),eventually_ge_atTop (q.setup.loss.K+1)] with N hu ho he hn hk
  intro a ha hr g A j hj x hx hc hp
  subst N
  have hg : 0 < g := div_pos a.i.coupling_pos (Real.sqrt_pos.mpr a.i.length_pos)
  obtain ⟨hs,hb⟩ := jump_budget hr hn hk
  have hpre {i} (hi : i ≤ j) : priorSafe a P i := fun l hl => hp l (hl.trans_le hi)
  refine ⟨sq_pos_of_pos hg,hc',sq_nonneg _,le_trans
    (mul_le_mul_of_nonneg_right (add_le_add_right (Nat.cast_le.mpr hj) _) (sq_nonneg _)) hs,
    a.r.logPoint_mono,hx,?_,?_,?_⟩
  · intro l hl'
    change ContinuousOn (raw a P l) (a.r.arc l)
    rcases (hl'.trans hj).eq_or_lt with h'|h'
    · rw [h',a.r.last_arc]
      exact continuousOn_singleton _ _
    exact (hd hr.origin hv hu.1 h' (hpre hl')).1
  · intro l hl' t ht htx
    have hh : l < a.r.k := by
      refine (hl'.trans hj).lt_of_ne ?_
      intro heq
      rw [heq,Mesh.logPoint,Mesh.logPoint,min_self,min_eq_right (Nat.le_succ _)] at ht
      exact lt_irrefl _ (ht.1.trans ht.2)
    obtain ⟨h₁,h₂⟩ := (hd hr.origin hv hu.1 hh (hpre hl')).2 t ht
    have ht' : t ∈ a.r.arc l := Ioo_subset_Icc_self ht
    have h₃ := (ho a rfl hr l hh.le t ht' (earlier hc hl' ht' htx) (hpre hl')).1
    exact ⟨h₁,h₂.trans (force_bound hC hg (hu.2 _ hr.corridor) h₃)⟩
  · intro l hl'
    have hh := he a rfl hr.origin l (hl'.trans_le hj) (hpre hl')
    dsimp only at hh
    rw [height_eq,height_eq,← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)] at hh
    exact hh.trans hb

end MeanPath
end Critical.Shield.Method
