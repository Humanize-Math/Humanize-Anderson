import Critical.ClockProfileBackwardWindow

/-! Apply the scalar comparison to a retained physical path up to a later time. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 175000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference


variable {t : ℝ}



namespace Backward


variable {S b q J₀ U₀ E : ℝ}


variable {ε R v₀ H : ℝ}


variable {c : ℝ}



structure Ready (r : v.Retained) (G : KineticMatrix) (i C N c ω : ℝ) : Prop where
  large : 1000000 ≤ c
  size : N = c^16
  constant : 256 ≤ C
  rate : 0 < ω
  slow : ω ≤ 1
  positive : 0 < i
  unit : i ≤ 1
  jacobian : 0 < Real.sqrt G.det
  cube : matrixCube G (1/8)
  symbol : v.p.a.ω = matrixSymbol G
  symm : ∀ i j, G i j = G j i
  count : (r.k:ℝ) ≤ c^18
  valid : ∀ j ≤ r.k, Valid r j
  powers : ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    0 < B r j G t ∧ B r j G t ≤ 1/c^14 ∧ 1/B r j G t ≤ c^18
  cap : ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    |α r j G t| ≤ c ∧ |α r j G t| + 13 ≤ C/2*ω
  time : ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)), radiusTime t ≤ 1/c^48
  even : ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    ∀ k, M r j (-k) t = M r j k t
  modes : ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    ∀ i l, |M r j 0 t - M r j (direction i l) t| ≤ 1/c^12
  trace : ∀ j ≤ r.k, ∀ t ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    |T r j G t| ≤ 4*(1/c^12)
  jumps : Segments.Changes (r:=r) (G:=G) (N:=N)
  zero : ∀ j < r.k, let x := r.logRadius (j+1)
    |amplitude r (j+1) x-amplitude r j x| ≤ 1/N^4

def Budget (N c : ℝ) := (1+c)*c^18*(1/N^4)+8*(1/N^4)

namespace Ready
variable (h : Ready r G i C N c ω)
include h

theorem jump (hj : j < r.k) :
    |scalar r j G i (r.logRadius (j+1))-scalar r (j+1) G i (r.logRadius (j+1))| ≤
      Budget N c := by
  obtain ⟨hb,_,hi⟩ := h.powers j hj.le _ (right_mem_Icc.mpr (r.ordered j hj.le))
  have he := (h.powers _ hj _ (left_mem_Icc.mpr (r.ordered (j+1) hj))).1
  obtain ⟨h₁,h₂⟩ := h.jumps j hj
  have h₃ := h.zero j hj
  dsimp only at h₃
  rw [amplitude_eq h.symbol he,amplitude_eq h.symbol hb,abs_sub_comm] at h₃
  rw [abs_sub_comm] at h₁ h₂
  exact jump_bound h.positive h.unit hb hi (h.cap _ hj _ (left_mem_Icc.mpr (r.ordered (j+1) hj))).1 h₃ h₁ h₂

theorem terminal (hj : j ≤ r.k)
    (ht : u ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    |scalar r j G i u| ≤ C/2*envelope c ω l u u := by
  obtain ⟨hb,hu,_⟩ := h.powers j hj u ht
  have hc : 1 ≤ c := by linarith only [h.large]
  have hp := zero_lt_one.trans_le hc
  exact terminal_bound hc (by linarith only [h.constant]) h.rate h.positive h.unit hb
    (hu.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hc (by decide))))
    (h.trace j hj u ht) (h.cap j hj u ht).2

variable [IsProbabilityMeasure μ]

theorem equation (hj : j ≤ r.k) (hl : r.logRadius j ≤ a) (hu : d ≤ r.logRadius (j+1))
    (hf : ∀ x ∈ Icc a d, Tests r j G i C c ω l u x) :
    Equation (scalar r j G i) C c ω l u a d := by
  have hs := Icc_subset_Icc hl hu
  refine ⟨continuous (h.valid j hj) h.symbol hl hu (fun x hx => (h.powers j hj x (hs hx)).1),?_⟩
  intro t ht
  have hx := Ioo_subset_Icc_self ht
  have he := hs hx
  obtain ⟨hb,hb',_⟩ := h.powers j hj t he
  exact ⟨_,_,derivative (h.valid j hj) (Ioo_subset_Ioo hl hu ht) h.symbol h.jacobian hb,
    bounds h.large h.constant h.rate h.positive h.unit h.symbol h.jacobian h.cube h.symm
      (h.time j hj t he) (h.even j hj t he) (h.modes j hj t he) (h.trace j hj t he)
      hb hb' (h.cap j hj t he).1 (hf t hx)⟩

end Ready
end Backward
end Critical.TwoLoop.Physical
