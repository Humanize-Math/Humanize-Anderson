import Critical.RingsShape

/-! The two cutoffs in a square partition have one and the same
compact transition collar. The IMS defect of the exterior cutoff
equals that of its complement, whose support is compact as well. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsPartitionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

open scoped ContinuousMap

def flip (b : Shape k) : Shape k where
  θ := 1-b.θ
  interval x := ⟨sub_nonneg.mpr (b.interval x).2,
    sub_le_self _ (b.interval x).1⟩
  smooth := by
    rw [show complexify (1-b.θ) = 1-complexify b.θ by
      ext x
      change ((1-b.θ x : ℝ):ℂ) = 1-(b.θ x:ℂ)
      rw [Complex.ofReal_sub,Complex.ofReal_one]]
    exact contDiff_const.sub b.smooth
  jet i x := by
    rw [show complexify (1-b.θ) = 1-complexify b.θ by
      ext y
      change ((1-b.θ y : ℝ):ℂ) = 1-(b.θ y:ℂ)
      rw [Complex.ofReal_sub,Complex.ofReal_one],unitCutoffJet_one_sub _ _ 0,norm_neg]
    exact b.jet i x

theorem flip_apply (b : Shape k) (u : UnitTorusDomain) :
    (flip b).cut u = u-b.cut u := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [(flip b).ae u,b.remainder u] with x hx hy
  rw [hx,hy]
  change ((1-b.θ x:ℝ):ℂ)*_ = _
  rw [Complex.ofReal_sub,Complex.ofReal_one]

structure Pair (z : UnitTorus) (s B : ℝ) where
  first : Gate z s B
  other : Gate z s B
  k : ℝ
  last : Shape k
  op : other.p.cut = (flip last).cut
  balance : ∀ u, first.p.cut (first.p.cut u) + last.cut (last.cut u) = u

theorem pairs : ∃ B : ℝ, 0 < B ∧ ∀ z : UnitTorus, ∀ {s : ℝ}, 0 < s → 9*s ≤ 1 →
    Nonempty (Pair z s B) := by
  obtain ⟨B,hB,h⟩ := Profile.layouts
  refine ⟨B,hB,?_⟩
  intro z s hs hu
  let w := 9*s/B
  have hw : 0 < w := by unfold w; positivity
  obtain ⟨hl,k,hk,hk',⟨d⟩⟩ := h hw (by unfold w; rw [mul_div_cancel₀ _ hB.ne'] : B*w ≤ 9*s) z
  let q := Profile.radius z (9*s)
  have he (x : UnitTorus) (hx : q x < 3) : d.η.θ x = 1 := by
    have hh := d.split x
    rw [d.switch.1 _ hx] at hh
    nlinarith only [hh,(d.η.interval x).1]
  have hf (x : UnitTorus) (hx : 4 < q x) : d.η.θ x = 0 := by
    have hh := d.split x
    rw [d.switch.2 _ hx] at hh
    nlinarith only [hh]
  have make (p : Shape k) (hin : ∀ x, q x < 3 → p.θ x = 1)
      (hout : ∀ x, 4 < q x → p.θ x = 0) : ∃ b : Gate z s B, b.p.cut = p.cut := by
    refine ⟨⟨fun x => 7-q x,k,p,d.θ,hk,?_,⟨w,hw,?_⟩,⟨?_,?_⟩,?_,?_,?_⟩,rfl⟩
    · unfold w at hk'
      rw [← mul_div_assoc,div_le_iff₀ hB] at hk'
      linarith only [hk',hB]
    · intro x y
      rw [sub_sub_sub_cancel_left,abs_sub_comm]
      exact hl x y
    · intro x hx
      change 7-q x < 3 at hx
      exact hout _ (by linarith only [hx])
    · intro x hx
      change 4 < 7-q x at hx
      exact hin _ (by linarith only [hx])
    · intro x hx hy
      change 2 ≤ 7-q x at hx
      change 7-q x ≤ 5 at hy
      exact d.band _ (by change 2 ≤ q x; linarith only [hy]) (by change q x ≤ 5; linarith only [hx])
    · intro x hx
      have hh : q x < 1 := Profile.near z (by positivity) hu x (by
        linarith only [mul_lt_mul_of_pos_right (lt_of_le_of_lt Real.pi_le_four (by norm_num : (4:ℝ) < 9/2)) hs,
          mul_le_mul_of_nonneg_left hx Real.pi_pos.le])
      exact ⟨hin _ (by linarith only [hh]),d.inner _ hh⟩
    intro x hx
    have hh : 8 < q x := lt_of_not_ge fun h' => by
      linarith only [Profile.far_bound z (by positivity) hu x h',hx,hs]
    exact ⟨hout _ (by linarith only [hh]),d.outer _ (by change 6 < q x; linarith only [hh])⟩
  obtain ⟨g,hg⟩ := make d.η he hf
  obtain ⟨f,hf'⟩ := make (flip d.χ)
    (fun x hx => by change 1-d.χ.θ x = 1; rw [d.switch.1 _ hx,sub_zero])
    (fun x hx => by change 1-d.χ.θ x = 0; rw [d.switch.2 _ hx,sub_self])
  refine ⟨⟨g,f,k,d.χ,hf',?_⟩⟩
  intro u
  rw [hg,add_comm]
  exact square_sum _ _ d.split _

namespace Pair
variable (p : Pair z s B) (u : UnitTorusDomain)

theorem masses : ‖(p.first.p.cut u:UnitTorusL2)‖^2 + ‖(p.last.cut u:UnitTorusL2)‖^2 =
    ‖(u:UnitTorusL2)‖^2 := by
  have hh := congrArg (fun v : UnitTorusDomain => (⟪(u:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ).re)
    (p.balance u)
  simp only [Submodule.coe_add,inner_add_right,p.first.p.self u,p.last.self u,Complex.add_re] at hh
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ)]
  exact hh

theorem outside (A : Hamiltonian) (ha : ∀ u v : UnitTorusDomain,
    ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ) :
    defect A p.other.p.cut u = defect A p.last.cut u := by
  have h : p.last.cut (u-p.last.cut u) = p.last.cut u - p.last.cut (p.last.cut u) := by
    apply Subtype.ext
    exact map_sub (torusMultiplication (complexify p.last.θ)) _ _
  have hx : (⟪A (p.last.cut u),(u:UnitTorusL2)⟫_ℂ).re =
      (⟪A u,(p.last.cut u:UnitTorusL2)⟫_ℂ).re := by
    rw [ha,← inner_conj_symm,Complex.conj_re]
  simp only [defect,p.op,flip_apply,h,Submodule.coe_sub,map_sub,inner_sub_left,inner_sub_right,
    Complex.sub_re,hx]
  ring

theorem sum (A : Hamiltonian) (ha : ∀ u v : UnitTorusDomain,
    ⟪A u,(v:UnitTorusL2)⟫_ℂ = ⟪(u:UnitTorusL2),A v⟫_ℂ) :
    (⟪A (p.first.p.cut u),(p.first.p.cut u:UnitTorusL2)⟫_ℂ).re +
      (⟪A (p.last.cut u),(p.last.cut u:UnitTorusL2)⟫_ℂ).re =
      (⟪A u,(u:UnitTorusL2)⟫_ℂ).re + defect A p.first.p.cut u + defect A p.other.p.cut u := by
  have hh := congrArg (fun v : UnitTorusDomain => (⟪A u,(v:UnitTorusL2)⟫_ℂ).re) (p.balance u)
  simp only [Submodule.coe_add,inner_add_right,Complex.add_re] at hh
  rw [p.outside u A ha,defect,defect]
  linarith only [hh]

end Pair
end Critical.Shield.Rings
