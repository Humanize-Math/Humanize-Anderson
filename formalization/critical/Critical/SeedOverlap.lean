import Critical.SeedScreened
import Critical.SeedKinetic
import Critical.SeedPerturb
import Critical.SeedLow

/-! Spectral part of the one-site majorant. At any partial mask the
time of the isotropic comparison is half the current squared radius.
The low spectral set contains all modes below the resulting threshold. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

structure Regions (n : ℕ) (t : ℝ) where
  E : Fin n → Set UnitTorus
  M : ℝ
  B : ℝ
  pos : 0 ≤ M ∧ 0 ≤ B
  measurable : ∀ i, MeasurableSet (E i)
  overlap : ∀ x, ∑ i, (E i).indicator (fun _ => (1:ℝ)) x ≤ M
  number : (n:ℝ) * Real.sqrt (t/2)^4 ≤ B

def Regions.price {n : ℕ} {t : ℝ} (e : Regions n t) (δ A : ℝ) :=
  A * (e.M * (2+2*ScreenCount.traceConstant/(5*δ)) + e.B)

private theorem trace_scaled {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) (v : LowProject.Basis)
    (J : Finset ℕ) :
    (∑ i ∈ J, (⟪v i, freeCorrection 1 a zero_lt_one ha (v i)⟫_ℂ).re) * Real.sqrt a^6 ≤
      ScreenCount.traceConstant := by
  rw [show Real.sqrt a^6 = a^3 by rw [show 6 = 2*3 from rfl,pow_mul,Real.sq_sqrt ha.le]]
  refine (mul_le_mul_of_nonneg_right (GapCount.exists_trace.choose_spec.2 ha hu v J)
    (pow_nonneg ha.le 3)).trans_eq ?_
  rw [mul_assoc,← mul_pow,inv_mul_cancel₀ ha.ne',one_pow,mul_one]
  rfl

variable {Z : Type} [MeasurableSpace Z] {cells : ℕ → ℕ} {L : ∀ i, CutLayer Z (cells i)}
  {ω : Z} {k : ℕ} {D δ B N : ℝ}

private theorem cap {t a : ℝ} (ht : 0 < t) (hl : Real.exp (-6*N) ≤ t)
    (hs : 10*δ ≤ 1/8) (ha : a*t ≤ 5*δ) : a ≤ Real.exp (6*N) := by
  apply le_of_mul_le_mul_right _ ht
  have hh := mul_le_mul_of_nonneg_left hl (Real.exp_pos (6*N)).le
  rw [← Real.exp_add,show 6*N + -6*N = 0 by ring,Real.exp_zero] at hh
  linarith only [hs,ha,hh]

def overlap (h : Run L ω k D δ B) (j : ℕ) (hj : j < k) (x : Cells.Mask (cells j))
    (hN : 1 ≤ N) (hl : Real.exp (-6*N) ≤ (L j).t) (hv : B/h.τ ≤ Real.exp (6*N))
    (e : Regions (cells j) (L j).t) {A : ℝ} (ha : 0 ≤ A) :
    let d := (L j).sample x
    let ρ := Real.sqrt ((L j).t/2)
    let J := low d ω δ (L j).t
    TraceOverlap (fun i => A*(TraceOverlap.square (e.E i) (d.damped ω) ρ (d.basis ω) J + ρ^4))
      (1+TraceOverlap.trace N (d.basis ω) (d.energy ω)) (e.price δ A) := by
  let d := (L j).sample x
  let a := (L j).t/2
  have hp := (L j).time
  have h₀ : 0 < a := half_pos hp
  have hu : (L j).t ≤ 1 := h.unit (j+1) hj
  have hi : a ≤ 1 := (half_le_self hp.le).trans hu
  have h₁ : 2*a = (L j).t := by unfold a; ring
  have hb : ‖d.V ω‖ ≤ Real.exp (6*N) := (h.partial_potential j hj x).trans hv
  have hd : 0 < 5*δ := by linarith only [h.positive]
  exact {
    N := N
    large := hN
    ρ := Real.sqrt a
    radius := Real.sqrt_pos.mpr h₀
    σ := 1
    damping := zero_lt_one
    small := le_rfl
    δ := 5*δ
    gap := hd
    M := e.M
    K := ScreenCount.traceConstant
    B := e.B
    A := A
    coeff := ⟨e.pos.1,ScreenCount.traceConstant_nonneg,e.pos.2,ha⟩
    E := e.E
    measurable := e.measurable
    multiplicity := e.overlap
    cells := e.number
    T := d.A ω
    R := d.damped ω
    L := freeCorrection 1 a zero_lt_one h₀
    v := d.basis ω
    e := d.energy ω
    mem := d.mem ω
    eigen := d.eig ω
    inverse := inverse d ω
    kinetic := energy_kinetic d ω hb
    J := low d ω δ (L j).t
    low := fun i he => by
      rw [Real.sq_sqrt h₀.le,show a = (L j).t/2 from rfl,← mul_div_assoc]
      exact div_le_div_of_nonneg_right ((mem_low d ω δ hp i).mp he) (by norm_num)
    cutoff := fun i he => abs_le.mpr ⟨energy_lower d ω hb i,
      cap hp hl h.small ((mem_low d ω δ hp i).mp he)⟩
    screened := fun i _ => by
      rw [Real.sq_sqrt h₀.le]
      exact h.partial_eigen j hj x a h₀ h₁ i
    screening_trace := trace_scaled h₀ hi _ _
    trace_eq := rfl
    local_cost := fun _ => le_rfl
    budget := by simp only [one_pow,inv_one,mul_one,Regions.price,le_refl] }

end Critical.Seed
