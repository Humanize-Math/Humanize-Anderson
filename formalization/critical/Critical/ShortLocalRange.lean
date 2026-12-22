import Critical.ShortLocalPair
import Critical.ContactQuarterGap

/-! A single weight works for every free correction and every
screened inverse below the larger of the two short radii. -/
noncomputable section
namespace Critical.ShortTest.ShortAt.Locality
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open Trajectory.FirstContact Decay RealAxis.HeatSymbol Shield.Alarm.Mass
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000

variable {l : C(UnitTorus,ℝ)} {S T : UnitTorusOperator} {δ κ w M N K c B : ℝ}

variable {k v b : ℝ}

private theorem random_green {Ω : Type} [MeasurableSpace Ω] {G : KineticMatrix}
    (hG : matrixCube G (1/8)) (hψ : Gauge l k)
    (hw : 0 < w) (hc : Decay.KernelCost (matrixHeat G hG) w b M)
    (hh : 4*k*w ≤ min b 1)
    (h₂ : (k*w)^2*(6+B+M) ≤ δ/2) (y : Contact Ω δ) (ω : Ω)
    (ha : y.a = matrixHeat G hG) (ht : y.S = w^2) (hv : Prepared (y.b.V ω) w B) :
    Pair l (y.G ω) (2/δ*w^2) := by
  have hd := y.pos
  refine pair_symm (by positivity) ?_ (y.a.sym_screen y.s y.b y.G y.inverse ω)
  intro u
  have hid := kinetic hG hψ.smooth hψ.nonneg hψ.jet
  have href : y.b.ref.D = (matrixKinetic G hG).D := y.principal.trans (by rw [ha,matrixKinetic_eq_heat])
  rw [← href] at hid
  have hc' : Error (y.b.A ω) l (6*k^2+k^2*B) :=
    hid.add (hv hψ (hh.trans (min_le_right _ _))) (y.b.symm ω) (y.b.apply ω)
  have heq : y.a.L y.s = Screen.corr (matrixHeat G hG) (w^2) := by
    rw [← ht,← ha,Contact.S,RealAxis.HeatSymbol.time,Screen.corr_radius y.a (Real.exp_pos _),Real.log_exp,neg_neg]
  have hl : Cost (y.a.L y.s) l (k^2*M) := by
    rw [heq]
    exact hc hψ (hh.trans (min_le_left _ _))
  have hs (x v : UnitTorusL2) :
      ⟪y.a.L y.s x,v⟫_ℂ = ⟪x,y.a.L y.s v⟫_ℂ := y.a.sym_L y.s _ _
  have herr : Error (y.T ω) l (δ/2/w^2) := by
    apply (hc'.add hl hs (y.a.screened_apply y.s (y.b.A ω))).mono
    rw [show 6*k^2+k^2*B+k^2*M = ((k*w)^2*(6+B+M))/w^2 by field_simp; ring]
    exact div_le_div_of_nonneg_right h₂ (sq_nonneg _)
  have hgap (x : UnitTorusDomain) : δ/w^2 * ‖(x:UnitTorusL2)‖^2 ≤
      (⟪y.T ω x,(x:UnitTorusL2)⟫_ℂ).re := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos hw),mul_comm _ (w^2),← ht]
    exact y.gap ω x
  have hi := div_lt_div_of_pos_right (half_lt_self hd) (sq_pos_of_pos hw)
  have hp := Decay.weighted (y.inverse ω) hgap hi hψ.smooth herr u
  rw [show (δ/w^2-δ/2/w^2)⁻¹ = 2/δ*w^2 by
    rw [← sub_div,show δ-δ/2 = δ/2 by ring,inv_div]; ring] at hp
  exact hp


structure Range (l : C(UnitTorus,ℝ)) (v C δ B : ℝ) : Prop where
  nn : 0 ≤ C
  free : ∀ (z : Record.Box) {w : ℝ}, 0 < w → w ≤ v →
    Pair l (green (a z) (w^2)) (2*w^2)
  corr : ∀ (z : Record.Box) {w : ℝ}, 0 < w → w ≤ v →
    Pair l (Screen.corr (a z) (w^2)) (C/w^2)
  real : ∀ (z : Record.Box) {w : ℝ}, 0 < w → w ≤ v →
    ∀ {Ω : Type} [MeasurableSpace Ω] (y : Contact Ω δ) (ω : Ω),
      y.a = a z → y.S = w^2 → Prepared (y.b.V ω) w B →
      Pair l (y.G ω) (2/δ*w^2)

theorem ranges (hd : 0 < δ) (hB : 0 ≤ B) :
    ∃ C κ : ℝ, 0 < κ ∧ ∀ {v : ℝ}, 0 < v → v ≤ 1 → 2*Real.pi*v ≤ 1 →
      Range (radial 0 v κ) v C δ B := by
  obtain ⟨A,hA,hg⟩ := exists_gauge
  obtain ⟨b,M,hb,hM,he⟩ := matrix_cost
  obtain ⟨d,C,hd',hC,hc⟩ := Shield.Alarm.Diag.weighted
  let η := min (min b 1) d
  let α := min δ 1
  let U := 6+B+M
  let ε := min (η/4) (Real.sqrt (α/2/U))
  have hη : 0 < η := by unfold η; positivity
  have hα : 0 < α := by unfold α; positivity
  have hU : 0 < U := by unfold U; positivity
  have hε : 0 < ε := by unfold ε; positivity
  let κ := ε/(A+1)
  have hk : 0 < κ := by unfold κ; positivity
  refine ⟨C,κ,hk,?_⟩
  intro v hv hu hp
  let k := A*κ/v
  have hψ : Gauge (radial 0 v κ) k := hg _ hv hk.le
  have hsmall {w : ℝ} (hw : 0 < w) (hle : w ≤ v) :
      4*k*w ≤ η ∧ (k*w)^2*U ≤ α/2 := by
    have H : k*w ≤ ε := by
      refine (mul_le_mul_of_nonneg_left hle hψ.nonneg).trans ?_
      unfold k
      rw [div_mul_cancel₀ _ hv.ne']
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hk.le).trans_eq
        (mul_div_cancel₀ ε (by positivity : A+1 ≠ 0))
    refine ⟨by linarith only [H.trans (min_le_left (η/4) _)],?_⟩
    exact (le_div_iff₀ hU).mp ((Real.le_sqrt (mul_nonneg hψ.nonneg hw.le)
      (by positivity : 0 ≤ α/2/U)).mp (H.trans (min_le_right _ _)))
  have ht {w : ℝ} (hle : w ≤ v) : 2*Real.pi*w ≤ 1 :=
    (mul_le_mul_of_nonneg_left hle (by positivity)).trans hp
  refine ⟨hC,?_,?_,?_⟩
  · intro z w hw hle
    obtain ⟨h₁,h₂⟩ := hsmall hw hle
    refine pair_symm (by positivity)
      (Contact.free_weight z.cube hψ hw (he z.cube hw (hle.trans hu) (ht hle))
        (h₁.trans ((min_le_left _ _).trans (min_le_left _ _))) ?_) ((a z).sym_short _)
    exact (mul_le_mul_of_nonneg_left (show 6+M ≤ U by unfold U; linarith only [hB])
      (sq_nonneg _)).trans (h₂.trans (div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)))
  · intro z w hw hle
    refine pair_symm (by positivity)
      (hc z.cube hw (hle.trans hu) (ht hle) _ ?_) ((a z).sym_L _)
    intro x y
    refine (le_abs_self _).trans ((hψ.lipschitz x y).trans ?_)
    rw [← mul_div_assoc d,le_div_iff₀ hw,mul_right_comm _ (dist x y)]
    exact mul_le_mul_of_nonneg_right ((hsmall hw hle).1.trans (min_le_right _ _)) dist_nonneg
  intro z w hw hle Ω _ y ω ha hs hv'
  obtain ⟨h₁,h₂⟩ := hsmall hw hle
  exact random_green z.cube hψ hw (he z.cube hw (hle.trans hu) (ht hle))
    (h₁.trans (min_le_left _ _)) (h₂.trans
      (div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num))) y ω ha hs hv'

end Critical.ShortTest.ShortAt.Locality
