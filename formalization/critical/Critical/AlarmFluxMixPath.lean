import Critical.AlarmFluxMixArc
import Critical.AlarmFluxMixCharge
import Critical.AlarmFluxMeanStart

/-! Movement of an outer heat test along the marked interpolation.
The time cost is proportional to the elapsed logarithmic radius. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance AlarmFluxMixPathInstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


variable {A y t C : ℝ} {p l : UnitTorus}


def discrepancy (r : Scan.Track v) (y : ℝ) (p l : UnitTorus) (j : ℕ) (x : ℝ) :=
  ∫ z, |heatPoint y p l (J r j x z) - meanJ r j x * heatPoint y p l 1| ∂supply P

theorem unit_price : ∃ C : ℝ, 0 ≤ C ∧ ∀ {y : ℝ}, Real.exp y ≤ 1/2 →
    ∀ p l, |heatPoint y p l 1| ≤ C := by
  obtain ⟨C,hC,h⟩ := unit_local (by norm_num : (0:ℝ) < 1/8)
  refine ⟨C,hC,?_⟩
  intro y hy p l
  let w := Real.exp y
  have hw : 0 < w := Real.exp_pos _
  have hs : w ≤ 1 := by unfold w; linarith only [hy]
  have ht := mul_pos (by norm_num : (0:ℝ) < 1/8) (sq_pos_of_pos hw)
  have he := (h hw hs (by linarith only [pow_le_one₀ hw.le hs (n := 2)])).decay
    (fun _ => 0) p l
  have hn := he.trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  rw [heatPoint_alt]
  change |w^4*(physicalHeatSmoothedKernel ht 1 (p,l)).re| ≤ C
  have h₀ : |(w^2)⁻¹*(physicalHeatSmoothedKernel ht 1 (p,l)).re| ≤ C*w⁻¹^6 := hn
  rw [abs_mul,abs_of_pos (by positivity : 0 < (w^2)⁻¹)] at h₀
  rw [abs_mul,abs_of_pos (by positivity : 0 < w^4)]
  exact (mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ (by positivity)).mp h₀)
    (by positivity : 0 ≤ w^4)).trans_eq (by field_simp; ring)

theorem discrepancy_start
    (h : v.p.Origin W φ L B) (hy : Real.exp y ≤ 1/2)
    (hc : |heatPoint y p l 1| ≤ C)
    (hx : Boot.start v ≤ y)
    (ha : Charge (supply P) (fun z => J (full v) 0 (Boot.start v) z - 1) (Boot.start v) A) :
    discrepancy (full v) y p l 0 (Boot.start v) ≤ (1+C)*A := by
  let r := full v
  let x := Boot.start v
  let e := heatPoint y p l
  obtain ⟨⟨a⟩,_,_⟩ := heat_moments r h (Nat.zero_le _) y p l
  have he := ha.2 y hx hy p l
  simp_rw [map_sub] at he
  have hm : |meanJ r 0 x - 1| ≤ A := by
    change |initialJ v - 1| ≤ A
    rw [initialJ_shift h]
    exact ha.1
  have hs := loss_add (μ := supply P) (integrable_const (e 1))
    (a.int (Boot.start_region v)) (r := e 1) (t := meanJ r 0 x * e 1)
  simp only [sub_self,abs_zero,integral_zero,zero_add] at hs
  refine hs.trans ((add_le_add he ?_).trans_eq (show A + A*C = (1+C)*A by ring))
  rw [← sub_one_mul,abs_mul]
  exact mul_le_mul hm hc (abs_nonneg _) ((abs_nonneg _).trans hm)

variable (r : Scan.Track v)

theorem discrepancy_jump (h : v.p.Origin W φ L B) (hj : j < r.k)
    (hy : Real.exp y ≤ 1/2) (hc : |heatPoint y p l 1| ≤ C) (hx : r.logRadius (j+1) ≤ y)
    (ha : Charge (supply P) (fun z => J r (j+1) (r.logRadius (j+1)) z - J r j (r.logRadius (j+1)) z)
      (r.logRadius (j+1)) A) :
    discrepancy r y p l (j+1) (r.logRadius (j+1)) ≤
      discrepancy r y p l j (r.logRadius (j+1)) + (1+C)*A := by
  let x := r.logRadius (j+1)
  obtain ⟨⟨a⟩,_,_⟩ := heat_moments r h hj.le y p l
  obtain ⟨⟨b⟩,_,_⟩ := heat_moments r h hj y p l
  have he := ha.2 y hx hy p l
  simp_rw [map_sub] at he
  have hm : |meanJ r (j+1) x - meanJ r j x| ≤ A := by
    obtain ⟨⟨u⟩,_,_⟩ := mode_moments r h hj.le
    obtain ⟨⟨w⟩,_,_⟩ := mode_moments r h hj
    change |(∫ z, Flux.pair unitVector unitVector (J r (j+1) x z) ∂supply P) -
      ∫ z, Flux.pair unitVector unitVector (J r j x z) ∂supply P| ≤ _
    rw [← integral_sub (w.int (r.outgoing hj)) (u.int (r.incoming hj))]
    simp_rw [← map_sub]
    exact ha.1
  refine (loss_add (μ := supply P) (r := meanJ r j x * heatPoint y p l 1) (a.int (r.incoming hj)) (b.int (r.outgoing hj))).trans ?_
  rw [add_assoc,← sub_mul,abs_mul]
  exact add_le_add le_rfl ((add_le_add he (mul_le_mul hm hc (abs_nonneg _)
    ((abs_nonneg _).trans hm))).trans_eq (by ring))

theorem discrepancy_arc (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hy : Real.exp y ≤ 1/2) (hc : |heatPoint y p l 1| ≤ C) (hs : r.logRadius j ≤ x)
    (ht : t ≤ r.logRadius (j+1)) (hxt : x ≤ t) (hty : t ≤ y)
    (ha : ∀ u ∈ Icc x t, Charge (supply P) (velocity r j u) u A) :
    discrepancy r y p l j t ≤ discrepancy r y p l j x + (1+C)*A*(t-x) := by
  rcases hxt.eq_or_lt with rfl|hxt
  · simp
  obtain ⟨⟨a⟩,⟨b⟩,he⟩ := heat_moments r h hj y p l
  have hi := first_arc a b he hs hxt.le ht
    (fun u hu => (ha u (Ioo_subset_Icc_self hu)).2 y (hu.2.le.trans hty) hy p l)
  have hm : |meanJ r j t - meanJ r j x| ≤ A*(t-x) := by
    obtain ⟨h₁,h₂⟩ := meanJ_deriv r h hj
    obtain ⟨u,hu,hu'⟩ := exists_hasDerivAt_eq_slope (meanJ r j) (driftJ r j) hxt
      (h₁.mono (Icc_subset_Icc hs ht)) (fun s ht' => h₂ s (Ioo_subset_Ioo hs ht ht'))
    have hl : |driftJ r j u| ≤ A := (ha u (Ioo_subset_Icc_self hu)).1
    rwa [hu',abs_div,abs_of_pos (sub_pos.mpr hxt),div_le_iff₀ (sub_pos.mpr hxt)] at hl
  refine (loss_add (μ := supply P) (r := meanJ r j x * heatPoint y p l 1) (a.int ⟨hs,hxt.le.trans ht⟩)
    (a.int ⟨hs.trans hxt.le,ht⟩)).trans ?_
  rw [add_assoc,← sub_mul,abs_mul]
  exact add_le_add le_rfl ((add_le_add hi (mul_le_mul hm hc (abs_nonneg _)
    ((abs_nonneg _).trans hm))).trans_eq (by ring))

end Critical.Shield.Alarm.OffBall.Source.Mark

