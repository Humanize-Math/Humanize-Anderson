import Critical.TangentThirdEdges

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3NetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3NetTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Method Shield.Method.Paths
open Tangent.Cubic (triple_swap triple_tail)
variable {j : ℕ} {S : Ω → Tape j} {x y z u v k : UnitTorus} {R ρ κ : ℝ}

theorem Ribbon.cluster (hx : Ribbon P S X x u w A L κ) (hy : Ribbon P S Y y v w B L κ)
    (hz : Ribbon P S Z z k w C L κ) (hw : 0 < w) (hd : 0 < D)
    (hl : 132*D ≤ L) (hk : 0 < κ) (hs : ThreeTape P S (D*w)) :
    ‖τ₃ μ X Y Z‖ ≤ 84*(w^2*A)*(w^2*B)*(w^2*C)*net w L (4*κ/11) x y z u v k := by
  let R := reach x y z u v k / 132
  have ha := hx.moment.lower
  have hb := hy.moment.lower
  have hc := hz.moment.lower
  have hn := mul_nonneg (mul_nonneg ha hb) hc
  rcases lt_or_ge (reach x y z u v k) (L*w) with hh|hh
  · exact (hx.moment.rms.triple_bound hy.moment hz.moment).trans
      ((by linarith only [hn] : 6*(w^2*A)*(w^2*B)*(w^2*C) ≤ 84*(w^2*A)*(w^2*B)*(w^2*C)).trans
        (le_mul_of_one_le_right (by positivity) (reach_short hh)))
  have he : reach x y z u v k = 132*R := by unfold R;ring
  have hv := hh.trans_eq he
  have hr : D*w ≤ R := by linarith only [hv,mul_le_mul_of_nonneg_right hl hw.le]
  have hr' := (mul_pos hd hw).trans_le hr
  have hh' := (hx.apart R hv).separate (hy.apart R hv) (hz.apart R hv)
    (Real.exp_pos _) (Real.exp_le_one_iff.mpr (by rw [neg_mul];exact neg_nonpos.mpr (by positivity))) hr' hs hr he.ge
  exact hh'.trans (mul_le_mul_of_nonneg_left (net_lower _ _ _ _ _ _ _ _ _) (by positivity))

theorem net_sum (p : Seed.Cover w) (hw : 0 < w) (hu : w ≤ 1) (hl : 0 < L)
    (hk : 0 < κ) (x : UnitTorus) :
    (∑ i, ∑ j, ∑ l, ∑ a, ∑ b,
      net w L κ x (p.center j) (p.center a) (p.center i) (p.center l) (p.center b)) ≤
      row L κ^5 := by
  let Q (x : UnitTorus) (i : Fin p.n) := edge w L κ x (p.center i)
  let Y := ∑ j, (Q x j * (∑ l, Q (p.center j) l))
  have hr := row_nn L κ
  have hs (x) : ∑ i, Q x i ≤ row L κ := row_bound p hw hu hl hk _
  have hn (x i) : 0 ≤ Q x i := edge_nn _ _ _ _ _
  have hy : 0 ≤ Y := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hn _ _) (Finset.sum_nonneg fun _ _ => hn _ _)
  have hc : Y ≤ row L κ^2 := by
    refine (Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (hs (p.center j)) (hn x j))).trans ?_
    rw [← Finset.sum_mul,sq]
    exact mul_le_mul_of_nonneg_right (hs x) hr
  have he : (∑ i, ∑ j, ∑ l, ∑ a, ∑ b,
      net w L κ x (p.center j) (p.center a) (p.center i) (p.center l) (p.center b)) =
      (∑ i, Q x i)*Y*Y := by
    rw [show (∑ i, Q x i)*Y*Y=Y*(Y*(∑ i, Q x i)) by ring]
    simp only [net,Y,Q,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    repeat' refine Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [he]
  exact (mul_le_mul (mul_le_mul (hs _) hc hy hr) hc hy (by positivity)).trans_eq (by ring)

end Residual
end Critical.Trajectory.FirstContact.Outer
