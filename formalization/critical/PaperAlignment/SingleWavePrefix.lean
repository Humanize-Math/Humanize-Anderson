import PaperAlignment.SingleWaveControl

/-! Part II, §19. The inverse estimates follow by restriction of the
actual full evolution. No additional gap estimate is assumed. -/
noncomputable section
namespace Critical.Readout
open Filter MeasureTheory Finset FixedMass PAM4D Absolute Modes
open scoped FixedMass InnerProductSpace
local instance singleWavePrefixFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {c D a : ℝ} {d : LocalPlan c} (e : d.Wave) {i : ℕ}
  {x : Record.Band φ W (scale i) D d.t a}
  (y : Meter d.rates i x) {l : ℕ}

theorem Meter.wave_path (hm : y.m < l) (hl : l ≤ x.layers.k)
    (hs : e.scheme.r i = d.s.r i)
    (hcap : ∀ j, l = j+1 → (x.layers.layer j).t ≤ (e.scheme.d i)^2 ∧
        (e.scheme.d i)^2 ≤ (1+10*x.layers.δ/2)*(x.layers.layer j).t)
    (ω : Ω × ℝ) :
    Nonempty (TensorPath e.scheme i (reference x.p) (10*x.layers.δ)
      (y.left.A ω) ((x.atLayer l).A ω)) := by
  obtain ⟨h,ha,hr,_⟩ := y.evolution ω
  rw [← ha]
  let g := h.evolution
  let z : Screen.Evolution h.a (fun j => Screen.form ((x.atLayer j).A ω)) h.t
      (10*x.layers.δ) l := {
    g with
    close := fun j hj => g.close j (hj.trans_le hl)
    times := fun j hj => g.times j (hj.trans_le hl)
    update := fun j hj => g.update j (hj.trans_le hl)
    split := fun j hj => g.split j (hj.trans_le hl)
    earlier := fun j hj => g.earlier j (hj.trans_le hl) }
  refine ⟨⟨fun j => Screen.form ((x.atLayer j).A ω),h.t,l,y.m,z,rfl,rfl,hm.le,?_,?_⟩⟩
  · rw [hs]
    exact hr
  · obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    rw [hj]
    exact hcap j hj

def Meter.wave_ends (hm : y.m < l) (hl : l ≤ x.layers.k)
    (hs : e.scheme.r i = d.s.r i)
    (hcap : ∀ j, l = j+1 → (x.layers.layer j).t ≤ (e.scheme.d i)^2 ∧
        (e.scheme.d i)^2 ≤ (1+10*x.layers.δ/2)*(x.layers.layer j).t) :
    TensorEndpoints e.rates i y.left (x.atLayer l) :=
  TensorEndpoints.of_evolution _ _ (mul_pos (by norm_num) x.layers.aux.1)
    y.allowance (matrixHeat_near (matrixCube_of_upper x.p.symm x.p.cube)
      (mul_pos (by norm_num) x.layers.aux.1) y.matrix) (y.wave_path e hm hl hs hcap)

end Critical.Readout
