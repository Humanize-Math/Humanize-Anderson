import Critical.TangentSlotJet
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance slotNearNestedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "U" => UnitTorusDomain
local notation "H" => UnitTorusL2
variable {r s B E P : ℝ} {x y : UnitTorus} {Q : KineticMatrix}
    {u v : U} {f g : H}

open Trajectory Trajectory.Body Method.Vary


private theorem nested_scaled {u : U} (hQ : matrixCube Q (1/8))
    (hr : 0 < r) (hs : 0 < s) (hsmall : s ≤ r^2)
    (p : Gate x r B) (hE : 0 ≤ E)
    (hp : ‖(matrixKinetic Q hQ).D u‖ ≤ P/s^2)
    (hm : mass x (128*r) u ≤ (E/s)^2) :
    let D := (matrixKinetic Q hQ).D
    (⟪D (p.p.cut u),(p.p.cut u:H)⟫_ℂ).re ≤
      (24*B^2*E^2+P*E)/s^3 := by
  intro D
  refine (p.cut_energy hQ hr hp (div_nonneg hE hs.le) hm).trans ?_
  have h₁ := div_le_div_of_nonneg_left (show 0 ≤ 24*B^2 by positivity) hs hsmall
  refine (add_le_add (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)) le_rfl).trans_eq ?_
  field_simp
  ring

theorem form_scaled (hQ : matrixCube Q (1/8)) (hr : 0 < r) (hr' : 9*(256*r) ≤ 1)
    (ht₀ : 0 < s) (hsmall : s ≤ r^2)
    (hp : 1 ≤ P) (hE : E ≤ 1) (hu : ‖(u:H)‖ ≤ P/s)
    (hu' : 2*‖torusFreeGenerator 1 u‖ ≤ P/s^2) (hv' : 2*‖torusFreeGenerator 1 v‖ ≤ P/s^2)
    (hf : Alarm.Inside f x r) (hg : Alarm.Inside g y r)
    (ht : ‖(u:H)-f‖ ≤ E/s) (hs : ‖(v:H)-g‖ ≤ E/s)
    (hd : 32769*r < dist x y) :
    ‖⟪(matrixKinetic Q hQ).D u,(v:H)⟫_ℂ‖ ≤
      (24*ringGain^2+2)*P^2*Real.sqrt E/s^3 := by
  obtain ⟨p⟩ := Rings.gates.choose_spec.2 x hr (by linarith only [hr,hr'])
  obtain ⟨q⟩ := Rings.gates.choose_spec.2 x (show 0 < 256*r by positivity) hr'
  let K := matrixKinetic Q hQ
  let C := (24*ringGain^2+1)*P^2/s^3
  have hP := zero_lt_one.trans_le hp
  have h₀ : 0 ≤ E := by
    have hh := mul_nonneg ((norm_nonneg _).trans ht) ht₀.le
    rwa [div_mul_cancel₀ _ ht₀.ne'] at hh
  have hu₀ : ‖K.D u‖ ≤ P/s^2 := free_upper _ hu'
  have hv₀ : ‖K.D v‖ ≤ P/s^2 := free_upper _ hv'
  have hx : (⟪K.D (p.p.cut u),(p.p.cut u:H)⟫_ℂ).re ≤ C := by
    have hm := (mass_upper x (128*r) (u:H)).trans (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    exact (nested_scaled hQ hr ht₀ hsmall p hP.le hu₀ hm).trans_eq
      (by change (24*ringGain^2*P^2+P*P)/s^3 = _; unfold C;ring)
  have hy : (⟪K.D (q.p.cut v),(q.p.cut v:H)⟫_ℂ).re ≤ C*E := by
    have hm := mass_off (x:=x) (r:=128*(256*r)) hg (by linarith only [hd]) hs
    have hq := nested_scaled hQ (by positivity : 0 < 256*r) ht₀
      (hsmall.trans (pow_le_pow_left₀ hr.le (by linarith only [hr]) 2)) q h₀ hv₀ hm
    refine hq.trans ?_
    have h₁ : E^2 ≤ P^2*E := by rw [sq];gcongr;exact hE.trans (one_le_pow₀ hp)
    have h₂ : P ≤ P^2 := le_self_pow₀ hp (by decide)
    refine (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left h₁
      (show 0 ≤ 24*ringGain^2 by positivity)) (mul_le_mul_of_nonneg_right h₂ h₀))
      (pow_nonneg ht₀.le 3)).trans_eq ?_
    unfold C
    ring
  have hC : 0 ≤ C := by unfold C; positivity
  have hh : ‖⟪K.D (p.p.cut u),(v:H)⟫_ℂ‖ ≤ C*Real.sqrt E := by
    rw [show K.D = (matrixKinetic Q hQ).D from rfl, p.nested q hr hQ]
    refine (kinetic_schwarz K _ _).trans ?_
    have hy' : 0 ≤ (⟪K.D (q.p.cut v),(q.p.cut v:H)⟫_ℂ).re := by
      linarith only [K.lower (q.p.cut v),sq_nonneg ‖(q.p.cut v:H)‖]
    refine (Real.sqrt_le_sqrt (mul_le_mul hx hy hy' hC)).trans_eq ?_
    rw [←mul_assoc,←sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hC]
  have heq : ⟪K.D u,(v:H)⟫_ℂ =
      ⟪(u:H)-(p.p.cut u:H),K.D v⟫_ℂ + ⟪K.D (p.p.cut u),(v:H)⟫_ℂ := by
    rw [K.symm,K.symm,inner_sub_left,sub_add_cancel]
  rw [show (matrixKinetic Q hQ).D = K.D from rfl,heq]
  have hs₀ := Real.le_sqrt_of_sq_le (show E^2 ≤ E by rw [sq]; exact mul_le_of_le_one_left h₀ hE)
  have hu₁ := (norm_inner_le_norm (𝕜:=ℂ) _ _).trans (mul_le_mul (p.cut_near hf ht) hv₀
    (norm_nonneg _) (by positivity))
  refine (norm_add_le _ _).trans ((add_le_add hu₁ hh).trans ?_)
  refine (add_le_add (mul_le_mul (div_le_div_of_nonneg_right hs₀ ht₀.le)
    (div_le_div_of_nonneg_right (le_self_pow₀ hp (n:=2) (by decide)) (sq_nonneg _))
    (by positivity) (by positivity)) le_rfl).trans_eq ?_
  unfold C
  field_simp
  ring

end Critical.Shield.Rings
