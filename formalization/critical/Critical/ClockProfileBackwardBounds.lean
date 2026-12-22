import Critical.ClockProfileEnvelope

/-! The pointwise connected estimates imply an unstable scalar equation with controlled remainder. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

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


def Tests (r : v.Retained) (j : ℕ) (G : KineticMatrix) (i C c ω l u t : ℝ) : Prop :=
  let b := B r j G t
  let z := T r j G t / b
  let E := Profile.price b ω l u t
  |J r j G t - (16*i+b*Profile.third i z)| ≤ C*E ∧
  |U r j G t - b*Profile.joined i z| ≤ C*E ∧
  |density r j G t - target i b (T r j G t)| ≤ C/16*envelope c ω l u t

theorem bounds (hc : 1000000 ≤ c) (hC : 256 ≤ C) (hw : 0 < ω)
    (hi : 0 < i) (hi' : i ≤ 1) (ha : v.p.a.ω = matrixSymbol G)
    (hg : 0 < Real.sqrt G.det) (hG : matrixCube G (1/8)) (hs : ∀ i j, G i j = G j i)
    (ht : radiusTime t ≤ 1/c^48)
    (he : ∀ k, M r j (-k) t = M r j k t)
    (hh : ∀ i l, |M r j 0 t - M r j (direction i l) t| ≤ 1/c^12)
    (hs' : |T r j G t| ≤ 4*(1/c^12))
    (hb : 0 < B r j G t) (hb' : B r j G t ≤ 1/c^14)
    (hm : |α r j G t| ≤ c) (hf : Tests r j G i C c ω l u t) :
    3/2 ≤ main r j G i t ∧ |forcing r j G i t| ≤ C/8*envelope c ω l u t := by
  obtain ⟨hj,hu,hv⟩ := hf
  have h₀ : 1 ≤ c := by linarith only [hc]
  have hp := zero_lt_one.trans_le h₀
  have h₁ : 1/c^13 ≤ 1/c^12 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h₀ (by decide))
  have h₂ : B r j G t ≤ 1/c^13 := hb'.trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h₀ (by decide)))
  have h₃ : |α r j G t * B r j G t| ≤ 1/c^13 := by
    rw [abs_mul,abs_of_pos hb]
    exact (mul_le_mul hm hb' hb.le hp.le).trans_eq (by field_simp; ring)
  have h₄ : 1/c^12 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ h₀)
  constructor
  · have h₅ := velocity_bound hi hi' hb h₂ h₃
    have h₆ : 16*(1/c^13) ≤ 1/2 := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num : (0:ℝ) < 2)]
      linarith only [hc,le_self_pow₀ h₀ (by decide : (13:ℕ) ≠ 0)]
    unfold main velocity
    linarith only [abs_le.mp h₅,h₆]
  have h₅ : radiusTime t*c ≤ 1/c^13*(1/c^12) := by
    have he := ht.trans (one_div_le_one_div_of_le (by positivity : 0 < c^26)
      (pow_le_pow_right₀ h₀ (by decide)))
    exact (mul_le_mul_of_nonneg_right he hp.le).trans_eq (by field_simp; ring)
  have ht₀ := Mass.pos t
  have h₆ := (le_mul_of_one_le_right ht₀.le h₀).trans h₅
  have h₇ : |radiusTime t*α r j G t| ≤ 1/c^13*(1/c^12) := by
    rw [abs_mul,abs_of_pos ht₀]
    exact (mul_le_mul_of_nonneg_left hm ht₀.le).trans h₅
  have hv₀ := h₃.trans (h₁.trans h₄)
  rw [← amplitude_eq ha hb] at hv₀
  have ht₁ := ht.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2)
    ((show (2:ℝ) ≤ c by linarith only [hc]).trans (le_self_pow₀ h₀ (by decide))))
  have h₈ := predict ha hg hG hs ht₁ hv₀ he (fun i l => (hh i l).trans h₄)
  rw [amplitude_eq ha hb] at h₈
  exact (source_bound hi hi' hb h₂ h₃ h₁ h₄ hs'
    (third_bound hi hi' hb (h₂.trans h₁) hs' hj)
    (joined_bound hi hi' hb (h₂.trans h₁) hs' hu)
    (raw_bound h₁ h₃ hs' h₆ h₈) h₇ hv).trans
    (absorb hc hC (floor hw) (under h₀ hb hb'))

end Backward
end Critical.TwoLoop.Physical
