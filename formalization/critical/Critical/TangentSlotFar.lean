import Critical.TangentSlotRings
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance slotFarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "U" => UnitTorusDomain
local notation "H" => UnitTorusL2
variable {r s B E P : ℝ} {x y : UnitTorus} {G : KineticMatrix}
    {u v : U} {f g : H}

theorem Gate.nested (p : Gate x r B) (q : Gate x (256*r) B) (hr : 0 < r)
    (hG : matrixCube G (1/8)) (u v : U) :
    let D := (matrixKinetic G hG).D
    ⟪D (p.p.cut u),(v:H)⟫_ℂ = ⟪D (p.p.cut u),(q.p.cut v:H)⟫_ℂ := by
  intro D
  have hh : Decay.Separate (fun z => dist z x/(128*r)) (128*r) 1 2
      (p.p.cut u) (v-q.p.cut v) := by
    refine ⟨by positivity,?_,by norm_num,?_,?_⟩
    · intro a b
      rw [← sub_div,abs_div,abs_of_pos (show 0 < 128*r by positivity),one_div,inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (abs_dist_sub_le a b x) (by positivity)
    · filter_upwards [p.p.ae u] with z hz ht
      have h := (one_lt_div (by positivity : 0 < 128*r)).mp ht
      rw [hz,(p.outside _ h).1,Complex.ofReal_zero,zero_mul]
    filter_upwards [q.p.remainder v] with z hz ht
    have h := (div_lt_iff₀ (by positivity : 0 < 128*r)).mp ht
    rw [hz,(q.inside z (by linarith only [h])).1,Complex.ofReal_one,sub_self,zero_mul]
  have he := hh.kinetic hG
  rw [Submodule.coe_sub,inner_sub_right] at he
  exact sub_eq_zero.mp he

/-- Uniform off-diagonal estimate, with the size of the leakage taken
to the one-half power by the positive form inequality. -/
theorem nested_pair (hG : matrixCube G (1/8)) (hr : 0 < r)
    (p : Gate x r B) (q : Gate x (256*r) B)
    (hp : 1 ≤ P) (hE : E ≤ 1) (hu : ‖(u:H)‖ ≤ P)
    (hu' : ‖(matrixKinetic G hG).D u‖ ≤ P) (hv' : ‖(matrixKinetic G hG).D v‖ ≤ P)
    (hf : Alarm.Inside f x r) (hg : Alarm.Inside g y r)
    (ht : ‖(u:H)-f‖ ≤ E) (hs : ‖(v:H)-g‖ ≤ E)
    (hd : 32769*r < dist x y) :
    ‖⟪(matrixKinetic G hG).D u,(v:H)⟫_ℂ‖ ≤ P*E+(24*B^2/r^2+1)*P^2*Real.sqrt E := by
  let K := matrixKinetic G hG
  let C := 24*B^2/r^2+1
  have hP := zero_lt_one.trans_le hp
  have he : 0 ≤ E := (norm_nonneg _).trans ht
  have hx : (⟪K.D (p.p.cut u),(p.p.cut u:H)⟫_ℂ).re ≤ C*P^2 := by
    have hm := (mass_upper x (128*r) (u:H)).trans (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    exact (p.cut_energy hG hr hu' hP.le hm).trans_eq (by unfold C;ring)
  have hy : (⟪K.D (q.p.cut v),(q.p.cut v:H)⟫_ℂ).re ≤ C*P^2*E := by
    have hm := mass_off (x:=x) (r:=128*(256*r)) hg (by linarith only [hd]) hs
    refine (q.cut_energy hG (by positivity) hv' he hm).trans ?_
    have h₀ : 24*B^2/(256*r)^2 ≤ 24*B^2/r^2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hr.le (by linarith only [hr]) 2)
    have h₁ : E^2 ≤ P^2*E := by rw [sq];gcongr;exact hE.trans (one_le_pow₀ hp)
    have h₂ : P ≤ P^2 := le_self_pow₀ hp (by decide)
    exact (add_le_add (mul_le_mul h₀ h₁ (sq_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right h₂ he)).trans_eq (by unfold C;ring)
  have h₀ : 0 ≤ C := by unfold C;positivity
  have hh : ‖⟪K.D (p.p.cut u),(v:H)⟫_ℂ‖ ≤ C*P^2*Real.sqrt E := by
    rw [show K.D = (matrixKinetic G hG).D from rfl, p.nested q hr hG]
    refine (kinetic_schwarz K _ _).trans ?_
    have hy' : 0 ≤ (⟪K.D (q.p.cut v),(q.p.cut v:H)⟫_ℂ).re := by
      linarith only [K.lower (q.p.cut v),sq_nonneg ‖(q.p.cut v:H)‖]
    refine (Real.sqrt_le_sqrt (mul_le_mul hx hy hy' (by positivity))).trans_eq ?_
    rw [←mul_assoc,←sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)]
  have heq : ⟪K.D u,(v:H)⟫_ℂ =
      ⟪(u:H)-(p.p.cut u:H),K.D v⟫_ℂ + ⟪K.D (p.p.cut u),(v:H)⟫_ℂ := by
    rw [K.symm,K.symm,inner_sub_left,sub_add_cancel]
  rw [show (matrixKinetic G hG).D = K.D from rfl,heq]
  refine (norm_add_le _ _).trans (add_le_add ?_ hh)
  rw [mul_comm P E]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul (p.cut_near hf ht) hv' (norm_nonneg _) he)

end Critical.Shield.Rings
