import Critical.AlarmMaskFactor
import Critical.AlarmPlateQuiet

/-! Exact factorisation of every change in the finite identity,
including the zero changes beyond the start of the mesh. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Visit
variable (b : Visit (law P : Measure (Space Ω)) scope) (hv : Regular b.p)

theorem nPos (hv : Regular b.p) : 0 < (⌊b.p.i.length⌋₊:ℝ) := by
  exact_mod_cast Nat.floor_pos.mpr hv.large.le

def spread (hv : Regular b.p) (i : ℕ) :=
  let t := b.p.r.t (b.prev i+1)
  let ht : 0 < t := b.p.r.pos _
  Screen.CutHeat.operator (div_pos ht (sq_pos_of_pos (b.nPos hv)))
    (Seed.χ_measurable t) (Seed.χ_range t)

theorem spread_norm (i : ℕ) : ‖b.spread hv i‖ ≤ 1 :=
  (Screen.CutHeat.of_radius (div_pos (b.p.r.pos (b.prev i+1)) (sq_pos_of_pos (b.nPos hv)))
    (div_pos (b.cellRadius_pos i) (by norm_num : (0:ℝ)<20))
    (Seed.χ_measurable _) (Seed.χ_range _) (Seed.χ_inner (b.p.r.pos _))).contract

def half (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hv : Regular b.p) (ω : Space Ω) (i : ℕ) :=
  HalfMask.op (b.factor i) ((b.paint W hv).m (b.prev i) ω) (b.spread hv i)

theorem half_norm (ω : Space Ω) (i : ℕ) :
    ‖b.half W hv ω i‖ ≤ Real.sqrt q.setup.M / (shrink q*shrink q^i) := by
  have ha := shrink_pos q
  refine (HalfMask.op_norm _ ((b.paint W hv).range _ ω) (b.spread_norm hv i)).trans ?_
  refine (Real.sqrt_le_sqrt (b.factor_range i).2).trans_eq ?_
  rw [Real.sqrt_div q.setup.nonneg,Real.sqrt_sq (by positivity : 0 ≤ shrink q*shrink q^i)]

theorem half_empty {i : ℕ} (hi : ¬ i < b.j) (ω : Space Ω) :
    b.half W hv ω i = 0 := by
  simp only [half,HalfMask.op,factor,if_neg hi,Real.sqrt_zero,Complex.ofReal_zero,zero_smul]

theorem change_eq (h₀ : b.p.Origin W φ L B) (ω : Space Ω) (i : ℕ) :
    (b.p.pre (b.prev i+1)).V ω - (b.p.pre (b.prev i)).V ω =
      Screen.correction q.setup.M (b.p.r.t (b.prev i+1)) (b.spread hv i)
        (Screen.multiplication ((b.paint W hv).m (b.prev i) ω)) := by
  have he (p : Course (Space Ω) m) (h : p.Origin W φ L B)
      (hp : 0 < (⌊p.i.length⌋₊:ℝ)) (j : ℕ) :
      let t := p.r.t (j+1)
      let Φ := Screen.CutHeat.operator (div_pos (p.r.pos (j+1)) (sq_pos_of_pos hp))
        (Seed.χ_measurable t) (Seed.χ_range t)
      let a := (m.rule W p.r p.a ⌊p.i.length⌋₊).paint p.r hp (p.pre 0)
      (p.pre (j+1)).V ω - (p.pre j).V ω =
        Screen.correction q.setup.M t Φ (Screen.multiplication (a.m j ω)) := by
    obtain ⟨N,k,c,x,G,hG,hn,r,_,_,_,_,_,rfl⟩ := h
    let d := sample φ (Seed.copy W 0) B k c (matrixKinetic G hG)
    let a := matrixHeat G hG
    let p' := (m.rule W r a ⌊k.length⌋₊).paint r hn d
    let f := p'.flow r hn
    let l := f.layer d j
    intro t Φ a'
    change l.start.V ω + l.U (fun _ => true) ω - l.start.V ω =
      Screen.correction q.setup.M t Φ (Screen.multiplication (p'.m j ω))
    rw [add_sub_cancel_left, CutLayer.U]
    have hk : l.K (fun _ => true) ω = Screen.multiplication (p'.m j ω) :=
      p'.full r hn d j ω
    rw [hk]
    rfl
  exact he b.p h₀ (b.nPos hv) (b.prev i)

theorem half_pair (h₀ : b.p.Origin W φ L B) (ω : Space Ω) (i : ℕ) (u w : UnitTorusL2) :
    ⟪b.half W hv ω i u,b.half W hv ω i w⟫_ℝ =
      b.time*(⟪u,((b.p.pre (b.j-i)).V ω-(b.p.pre (b.j-(i+1))).V ω) w⟫_ℂ).re := by
  by_cases hi : i < b.j
  · have he : b.j-i = b.prev i+1 := by unfold prev; omega
    rw [he,show b.j-(i+1) = b.prev i by rfl,b.change_eq hv h₀,half,factor,if_pos hi]
    have hh : 0 < b.time := b.p.r.pos _
    exact HalfMask.op_gram (mul_nonneg q.setup.nonneg (div_nonneg hh.le (b.p.r.pos _).le))
      _ ((b.paint W hv).range _ _) _ _ _
  · rw [b.half_empty hv hi,Nat.sub_eq_zero_of_le (le_of_not_gt hi),
      Nat.sub_eq_zero_of_le (by omega : b.j ≤ i+1),sub_self]
    simp

end Visit
end Critical.Shield.Alarm
