import Critical.TangentSlotSides
import Critical.SpatialRestartTail
import Critical.TransitSparseIncoming
import Critical.AnnulusPointBudget
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance slotTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}


open Cubic (Channels readings)
open Cubic.Warm



open Alarm Critical.Collar

variable {E P : ℝ} {x : UnitTorus} {z : Z} {f : H}

theorem slot_graph (hp : 12 ≤ P) (hV : ‖a.b.V z‖ ≤ P) (hs : a.S⁻¹ ≤ P)
    (hf : ‖f‖ ≤ P) (hg : ‖a.G z f‖ ≤ P) :
    2*‖torusFreeGenerator 1 (lift a z f)‖ ≤ P^3 := by
  let u := lift a z f
  let L := a.a.L a.s
  have hh : ‖torusFreeGenerator 1 u‖ ≤ 2*‖a.b.ref.D u‖ := by
    have hu := norm_sub_norm_le (torusFreeGenerator 1 u) (a.b.ref.D u)
    rw [norm_sub_rev] at hu
    linarith only [hu,a.b.ref.near u]
  have he : a.b.ref.D u = f - (a.b.V z (a.G z f) + L (a.G z f)) := by
    have he : a.T z u = f := (a.inverse z).apply_inverse f
    rw [Contact.T,RealAxis.HeatSymbol.screened_apply,Sample.apply,add_assoc] at he
    exact eq_sub_of_add_eq he
  have hL : ‖L‖ ≤ P := by
    unfold L RealAxis.HeatSymbol.L
    exact (torusFourierMultiplier_norm_le _ _ _).trans hs
  have hq : ‖a.b.ref.D u‖ ≤ P+(P*P+P*P) := by
    have hn := (norm_nonneg _).trans hf
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add hf
      ((norm_add_le _ _).trans (add_le_add
        (((a.b.V z).le_of_opNorm_le hV _).trans (mul_le_mul_of_nonneg_left hg hn))
        ((L.le_of_opNorm_le hL _).trans (mul_le_mul_of_nonneg_left hg hn)))))
  change 2*‖torusFreeGenerator 1 u‖ ≤ P^3
  linarith only [hh,hq,le_self_pow₀ (show 1 ≤ P by linarith only [hp]) (n:=2) (by decide),
    mul_le_mul_of_nonneg_right hp (sq_nonneg P)]

theorem slot_cut {b κ : ℝ} (hb : Spatial.Small b) (hk : 0 < κ)
    (hr : 0 < r) (ht : r ≤ 1) (u : UnitTorusDomain)
    (hu : ‖Decay.weight (-Decay.radial x b κ) (u:H)‖ ≤ P) :
    ∃ v : UnitTorusDomain, Alarm.Inside (v:H) x (14*r) ∧
      ‖(u:H)-(v:H)‖ ≤ Real.exp (-(κ/b*(r/24))) * P := by
  obtain ⟨B,hB,hLayout⟩ := Profile.layouts
  obtain ⟨k,_,_,⟨p⟩⟩ := (hLayout (w:=r/B) (r:=r) (div_pos hr hB)
    (mul_div_cancel₀ _ hB.ne').le x).2
  refine ⟨p.τ.cut u,?_,(Room.cutoff_tail hr ht p u
    ((dist_self _).trans_le (by positivity)) hb.pos hb.unit hk.le).trans
      (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)⟩
  filter_upwards [p.τ.ae u] with y hy
  intro he
  have hq : 8 < Profile.radius x r y := lt_of_not_ge fun hl =>
    he (Profile.far_bound x hr ht y hl)
  rw [hy,p.endpt _ hq,Complex.ofReal_zero,zero_mul]

theorem slot_side {b κ : ℝ} (hb : Spatial.Small b) (hk : 0 < κ)
    (hr : 0 < r) (ht : r ≤ 1) (hp : 12 ≤ P) (hv : ‖a.b.V z‖ ≤ P) (hs : a.S⁻¹ ≤ P)
    (hf : ‖f‖ ≤ P) (hg : ‖a.G z f‖ ≤ P)
    (hu : ‖Decay.weight (-Decay.radial x b κ) (a.G z f)‖ ≤ P)
    (he : Real.exp (-(κ/b*(r/24))) * P ≤ E) : SlotSide a z f x (14*r) (P^3) E := by
  have hP := le_self_pow₀ (show 1 ≤ P by linarith only [hp]) (n:=3) (by decide)
  obtain ⟨v,hv',hm⟩ := slot_cut hb hk hr ht (lift a z f) hu
  exact ⟨hf.trans hP,hg.trans hP,slot_graph a hp hv hs hf hg,v,hv',hm.trans he⟩

theorem slot_weight (Z : Type) [MeasurableSpace Z] {β : ℝ} (hβ : 0 < β) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 ≤ C ∧ ∀ {b}, Spatial.Small b →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (a : Contact Z β) (z : Z),
      a.a = matrixHeat G hG → a.S = b^2 → Decay.Prepared (a.b.V z) b Method.heatCost →
      ∀ x, ‖Decay.weight (-Decay.radial x b κ) (a.G z (Reading.pulse a x))‖ ≤ C := by
  obtain ⟨κ,C,hκ,hC,h⟩ := Spatial.heatAtom_solution Z hβ
  refine ⟨κ,C,hκ,hC,?_⟩
  intro b hb G hG a z ha hs hp x
  have ht := Real.exp_log hb.pos
  have hm := h (ht.symm ▸ hb : Spatial.Small (Real.exp (Real.log b))) hG a z ha
    (hs.trans (congrArg (·^2) ht.symm)) (by rw [ht]; exact hp) x
  have heq : Spatial.heatAtom (Real.log b) x = (a.S:ℂ) • Reading.pulse a x := by
    have he' : a.S = Real.exp (Real.log b) ^ 2 := by rw [ht,hs]
    unfold Reading.pulse Spatial.heatAtom
    congr 1
    · rw [he']
    congr 2
    exact he'.symm
  rw [heq,ht,←hs,map_smul,map_smul,_root_.norm_smul,Complex.norm_real,
    Real.norm_of_nonneg a.positive.le,mul_comm C] at hm
  exact le_of_mul_le_mul_left hm a.positive

end Critical.Shield.Method.Vary.Gauge.Shot
