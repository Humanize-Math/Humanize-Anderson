import Critical.TransitHeatReading
import Critical.TransitCloudFactors

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatAmountInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot

private theorem initial_price {i D : ℕ} (hj : j < s.grid.k) (hi : i ≤ j)
    (ht : s.grid.t (j+1) ≤ A^D*s.grid.t (i+1)) :
    Shot.price s i j * s.grid.t (j+1) ≤ 2*q.setup.M*q.setup.loss.K*A^(D+1) := by
  have ha := s.pos
  have hp := q.setup.nonneg
  have hi' := s.grid.pos i
  have hj' := s.grid.pos (j+1)
  have hc : s.grid.t (i+1) ≤ 2*s.grid.t i := by
    refine (s.grid.step i (hi.trans_lt hj)).2.trans (mul_le_mul_of_nonneg_right ?_ hi'.le)
    linarith only [q.setup.step,q.setup.small]
  have hw : s.grid.t (j+1) ≤ A^D*(2*s.grid.t i) :=
    ht.trans (mul_le_mul_of_nonneg_left hc (pow_nonneg ha.le _))
  have hk : 0 ≤ q.setup.loss.K*A := (Nat.cast_nonneg _).trans s.grid.count
  refine (mul_le_mul_of_nonneg_right (price_le s i j hj.le) hj'.le).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_right s.grid.count (by positivity)) hw
    hj'.le (by positivity)).trans_eq ?_
  field_simp
  ring

private theorem parts {A u t b p C E ε P Q : ℝ} (hb : 0 < b) (hu : 0 < u)
    (ht : 0 < t) (hC : 0 ≤ C) (hp : 0 ≤ p) (hE : 0 ≤ E)
    (h₁ : p*t ≤ P) (h₂ : t ≤ A*u) :
    let F := t/b*C
    let L := C+(p*F+(2/t+2/u)*F)
    let e := p*(E*F+t*Real.sqrt (ε/Q))
    0 ≤ L ∧ L ≤ C+(P+2+2*A)*(C/b) ∧
    0 ≤ e ∧ e ≤ P*(E*(C/b)+Real.sqrt (ε/Q)) := by
  dsimp only
  refine ⟨by positivity,?_,by positivity,?_⟩
  · have hh : t/u ≤ A := (div_le_iff₀ hu).mpr h₂
    have he : p*t+2+2*(t/u) ≤ P+2+2*A := by linarith only [h₁,hh]
    have eq : p*(t/b*C)+(2/t+2/u)*(t/b*C) = (p*t+2+2*(t/u))*(C/b) := by
      field_simp
      ring
    rw [eq]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he (by positivity))
  · exact (show p*(E*(t/b*C)+t*Real.sqrt (ε/Q)) = p*t*(E*(C/b)+Real.sqrt (ε/Q))
      by ring).le.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))


namespace Room
variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k)
    (z : ℕ → Ω) {X η C ε : ℝ} {d : ℕ}
local notation "c₀" => h.faceContact hj
local notation "d₀" => h.faceContact hi
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)

theorem heat_amount (e : Envelope m A d K η C ε X) (hij : i ≤ j) (ht : t₀ ≤ A^d*t₁) :
    h.compactPrice hj hi C ≤ X^3 ∧ h.warmLoss hj (i := i) C ε ≤ X^3*Real.exp (-η*A) := by
  obtain ⟨_,h₂,_,h₄⟩ := parts (ε := ε) (Q := 10*q.setup.δ) q.beta (s.grid.pos _) (s.grid.pos _)
    e.preimage (price_nonneg s i j) (show 0 ≤ leak ⌊A⌋₊ by unfold leak; positivity)
    (initial_price hj hij ht) ht
  dsimp only [compactPrice,warmLoss,columnSize]
  rw [h.face_time hj,h.face_time hi]
  exact ⟨h₂.trans e.size.2,h₄.trans e.residue.2⟩

include h in
private theorem update_size (hij : i ≤ j) :
    ‖s.potentialAt j w z - s.potentialAt i w z‖ ≤ Shot.price s i j := by
  induction hij with
  | refl => simp [Shot.price]
  | @step l hl ih =>
    have hu : ‖s.update l (h.mask l z)‖ ≤ priceAt s l := by
      refine (update_norm s l (h.mask l z) zero_le_one ?_).trans_eq (mul_one _)
      intro y
      have hr : h.mask l z y ∈ Set.Icc (0:ℝ) 1 := ψ_range _
      rw [abs_of_nonneg hr.1]
      exact hr.2
    rw [h.evolve,add_sub_right_comm,Shot.price,Finset.sum_Ico_succ_top hl]
    exact (norm_add_le _ _).trans (add_le_add ih hu)

theorem patch_size (e : Envelope m A d K η C ε X) (hij : i ≤ j) (ht : t₀ ≤ A^d*t₁) :
    ‖increment (c₀) (d₀) z‖*t₀ ≤ 3*X := by
  have hc := h.update_size z hij
  rw [h.potential,h.potential] at hc
  have ha (a : Contact (ℕ → Ω) β) : ‖a.a.L a.s‖ ≤ a.S⁻¹ := by
    unfold RealAxis.HeatSymbol.L
    exact torusFourierMultiplier_norm_le _ _ _
  have hh : ‖increment (c₀) (d₀) z‖ ≤ Shot.price s i j + ((c₀).S⁻¹+(d₀).S⁻¹) :=
    (norm_add_le _ _).trans (add_le_add hc ((norm_sub_le _ _).trans (add_le_add (ha _) (ha _))))
  rw [h.face_time hj,h.face_time hi] at hh
  refine (mul_le_mul_of_nonneg_right hh (s.grid.pos _).le).trans ?_
  have h₁ := (initial_price hj hij ht).trans e.count
  have h₂ : (t₁)⁻¹*t₀ ≤ X := ((inv_mul_le_iff₀ (s.grid.pos _)).mpr
    (ht.trans_eq (mul_comm _ _))).trans e.length_ratio
  rw [add_mul,add_mul,inv_mul_cancel₀ (s.grid.pos _).ne']
  linarith only [h₁,h₂,e.large]

end Room

end Gauge
end Critical.Shield.Method.Vary
