import Critical.RingsPower
import Critical.RingsPartition

/-! A near-minimizer for a local Rayleigh test need not be an
eigenfunction. Testing against its exterior part gives an upper bound
for its energy on the interior part of a square partition. -/
noncomputable section
namespace Critical.Shield.Rings
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology
local instance ringsRayleighInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000
local notation "ν₀" => (volume : Measure UnitTorus)
variable {r s t w k D C B n M : ℝ} {a : RealAxis.HeatSymbol} {z : UnitTorus}
    {G : KineticMatrix} {A : Hamiltonian} {V : UnitTorusOperator}

variable {δ ε d K R : ℝ} {S : Set UnitTorus} {u : UnitTorusDomain}

structure Low (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t δ ε : ℝ)
    (S : Set UnitTorus) (u : UnitTorusDomain) : Prop where
  supported : Screen.Supported u S
  near : ∃ μ : ℝ, μ ≤ 6*δ/t ∧
    (∀ v, Screen.Supported v S → μ*Screen.mass v ≤ Screen.level a (Screen.form A) t v) ∧
    Screen.level a (Screen.form A) t u ≤ (μ+ε/t)*Screen.mass u

private theorem expand (a : RealAxis.HeatSymbol) (A : Hamiltonian) (t : ℝ) (u : UnitTorusDomain)
    (p : Cut) : defect (Local.op a A t) p u =
      defect A p u + defect (embed (Screen.corr a t)) p u := by
  simp only [defect,Local.op,LinearMap.add_apply,inner_add_left,Complex.add_re,embed,
    LinearMap.comp_apply,ContinuousLinearMap.coe_coe,Submodule.subtype_apply]
  ring

namespace Low
variable (h : Low a A t δ ε S u) (v : Alarm.Stage a A t δ)
include h

include v in
theorem interior (b : Pair z s B) :
    (⟪A (b.first.p.cut u),(b.first.p.cut u:UnitTorusL2)⟫_ℂ).re ≤
      6*δ/t*‖(b.first.p.cut u:UnitTorusL2)‖^2 + ε/t*‖(u:UnitTorusL2)‖^2 +
      (defect A b.first.p.cut u + defect (embed (Screen.corr a t)) b.first.p.cut u) +
      (defect A b.other.p.cut u + defect (embed (Screen.corr a t)) b.other.p.cut u) := by
  obtain ⟨μ,hμ,hmin,hnear⟩ := h.near
  have hc := hmin (b.last.cut u) (by
    filter_upwards [h.supported,b.last.ae u] with x hx hy hz
    rw [hy,hx hz,mul_zero])
  have hs := b.sum u (Local.op a A t) (Local.op_symm a t v.symm)
  rw [expand,expand] at hs
  rw [Alarm.level_eq,Screen.mass] at hc hnear
  have hpos : (⟪A (b.first.p.cut u),(b.first.p.cut u:UnitTorusL2)⟫_ℂ).re ≤
      (⟪Local.op a A t (b.first.p.cut u),(b.first.p.cut u:UnitTorusL2)⟫_ℂ).re := by
    rw [← Alarm.level_eq,Screen.level,Screen.form]
    exact le_add_of_nonneg_right (Screen.corr_pos a v.pos _)
  have he := mul_le_mul_of_nonneg_right hμ (sq_nonneg ‖(b.first.p.cut u:UnitTorusL2)‖)
  linarith only [hc,hnear,hs,hpos,he,congrArg (μ * ·) (b.masses u)]

include v in
theorem total (p : Patch R K) (b : ∀ i, Pair (p.center i) s B)
    (hK : 0 ≤ K) (hd : 0 < δ) (he : (p.I.card:ℝ)*ε ≤ 1) (hr : 128*s ≤ R) :
    (∑ i ∈ p.I, (⟪A ((b i).first.p.cut u),((b i).first.p.cut u:UnitTorusL2)⟫_ℂ).re) ≤
      (6*δ*K+1+4*K)/t*‖(u:UnitTorusL2)‖^2 +
      (∑ i ∈ p.I, defect A (b i).first.p.cut u) +
      ∑ i ∈ p.I, defect A (b i).other.p.cut u := by
  have ht := v.pos
  have hx := Finset.sum_le_sum (s:=p.I) (fun i _ => h.interior v (b i))
  simp only [Finset.sum_add_distrib] at hx
  rw [← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at hx
  have hn := mul_le_mul_of_nonneg_left (p.clip_sum (fun i => (b i).first) hr u)
    (by positivity : 0 ≤ 6*δ/t)
  change 6*δ/t*(∑ i ∈ p.I, ‖((b i).first.p.cut u:UnitTorusL2)‖^2) ≤ _ at hn
  have hc (g : ∀ i, Gate (p.center i) s B) :
      (∑ i ∈ p.I, defect (embed (Screen.corr a t)) (g i).p.cut u) ≤
        2*t⁻¹*K*‖(u:UnitTorusL2)‖^2 := by
    refine (p.crude g hK hr u _).trans ?_
    gcongr; exact Alarm.TestingScale.corr_size a ht
  have he' := mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ t⁻¹*‖(u:UnitTorusL2)‖^2)
  simp only [div_eq_mul_inv] at hx hn ⊢
  linarith only [hx,hn,he',hc (fun i => (b i).first),hc (fun i => (b i).other)]

end Low
end Critical.Shield.Rings
