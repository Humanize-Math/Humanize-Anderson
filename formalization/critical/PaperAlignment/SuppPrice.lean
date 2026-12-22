import PaperAlignment.SuppLocal

/-! Charges for replacing an earlier boundary by a single local term. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology OffBall.Source
open scoped FixedMass NNReal InnerProductSpace
local instance suppPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 90000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β N K B L J : ℝ} {q : Plan β} {m : Method q.setup}
open Alarm.OffBall Vary MeanPath Spatial SmallBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent.Even
variable {κ n H c ρ : ℝ} {D p v o : ℕ}


open Set


theorem overhead_bound (ha : 4 ≤ n) (hh : 0 < H) (D : ℕ) (c : ℝ) :
    let b := Real.exp (c*n)*H
    let M := Real.exp ((2*c+1)*n)*H
    let ε := Real.exp (-n)*H
    let F := Real.exp (-(2*c+2)*n)
    (n^D*H+(ε+M⁻¹*b^2))+F*M ≤ n^(D+1)*H ∧ ε+M⁻¹*b^2 ≤ 2*ε := by
  intro b M ε F
  have he : M⁻¹*b^2 = ε := by
    rw [←div_eq_inv_mul,div_eq_iff (by unfold M;positivity : M ≠ 0)]
    unfold b M ε
    rw [mul_pow,←Real.exp_nat_mul,mul_mul_mul_comm,←Real.exp_add]
    push_cast
    ring_nf
  have hf : F*M = ε := by
    unfold F M ε
    rw [←mul_assoc,←Real.exp_add]
    ring_nf
  have ht : ε ≤ H := mul_le_of_le_one_left hh.le
    (Real.exp_le_one_iff.mpr (by linarith only [ha]))
  have h₀ : H ≤ n^D*H := le_mul_of_one_le_left hh.le
    (one_le_pow₀ (by linarith only [ha]))
  rw [he,hf,pow_succ]
  constructor
  · have hh' := mul_le_mul_of_nonneg_right ha (hh.le.trans h₀)
    linarith only [hh',h₀,ht]
  exact (two_mul ε).symm.le

theorem single_price {X Y : (ℕ → Ω) → ℂ} {S : Set (ℕ → Ω)} {x : UnitTorus}
    (hs : MeasurableSet S) (hp : p ≠ 0) (hn : 4 ≤ n) (hh : 0 < H)
    (hy : Measurable[(rawInfo W (Metric.closedBall x ρ)).space] Y)
    (hx : Bound ((ν₀).restrict S) p X (n^D*H))
    (hb : Bound ((ν₀).restrict S) (2*p) X (Real.exp (c*n)*H))
    (he : Bound ((ν₀).restrict S) p (fun z => X z - Y z) (Real.exp (-n)*H))
    (hf : (ν₀).real Sᶜ ≤ Real.exp (-(2*c+2)*n)^p) :
    Pieces W ρ p (fun z => ‖S.indicator X z‖)
      (n^(D+1)*H) (Real.exp ((2*c+1)*n)*H) (2*(Real.exp (-n)*H)) := by
  obtain ⟨Λ,u,π,Z,R,hZ,hz,hl,h₁,h₂,hr,hd⟩ :=
    single_local hs hp (show 0 < Real.exp ((2*c+1)*n)*H by positivity)
      (Real.exp_pos _).le hy hx hb he hf
  obtain ⟨ha,hb'⟩ := overhead_bound hn hh D c
  exact ⟨Λ,u,π,Z,R,hZ,hz,hl,fun t => (h₁ t).mono ha,h₂,hr.mono hb',hd⟩

end Critical.Shield.Method
