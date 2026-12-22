import Critical.TangentDuoCrudeAverage
import Critical.TangentDuoCrudeBudget
import Critical.AnnulusPointRoute
import Critical.AnnulusEvenCap

noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance crudeScaledFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
set_option maxRecDepth 3500

open Metric Channel Even
namespace Lattice
open scoped Classical
variable {n d : ℕ} {R r : ℝ} {x t : UnitTorus}

open Critical.Shield.Method.Vary.Gauge.Room
variable {K L : ℕ} {A M B g : ℝ} {m : Fin K → ℕ}
    {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    [StandardBorelSpace Ω] [Nonempty Ω]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {a : Fin (n+1) → Channel}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Ix" => Tag m L
local instance crudeScaledSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance crudeScaledBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
local instance crudeScaledVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option synthInstance.maxHeartbeats 120000

variable {u : Fin K} {D : GridPairs UnitTorus (Tag m L) A}
    {N θ ε δ σ H Y ρ τ : ℝ}
open Critical.Shield.Method.Vary.Gauge.Board FreeSum Radii

theorem crude_fee_bound (h : CrudeBudget N θ M ε) (hg : 0 < g) (hd : g/4 ≤ |δ|)
    (hσ : 0 < σ) (hH : 0 ≤ H) (hY : 0 ≤ Y) (hρ : 0 ≤ ρ) (hr : ρ ≤ 2*τ) :
    σ * (crudeFee 64 (Radii.window N M) ρ
      (cellPrice N M * (2*Y + reserve N H) / σ) / |δ|) ≤ N^ε/g * τ^2 * (Y+H) := by
  have hn := zero_lt_one.trans_le h.large
  have he := zero_le_one.trans (pairCost_one 64)
  have hc : 0 ≤ cellPrice N M := by unfold cellPrice; positivity
  have hres : reserve N H ≤ H := by
    unfold reserve
    rw [←Real.rpow_add hn]
    have h₁ := Real.rpow_le_one_of_one_le_of_nonpos h.large
      (show (1/5000:ℝ)+ -1/8 ≤ 0 by norm_num)
    linarith only [hH,mul_le_mul_of_nonneg_right h₁ hH]
  have hres₀ : 0 ≤ reserve N H := by unfold reserve; positivity
  have hδ := (by positivity : 0 < g/4).trans_le hd
  let c := 50*(1+pairCost 64)*(2*(2*(Radii.window N M+1))+1)^2 * cellPrice N M
  have hc' : 0 ≤ c := by unfold c; positivity
  calc
    _ = c * ρ^2 * (2*Y + reserve N H) / |δ| := by
      unfold c crudeFee
      field_simp
      ring
    _ ≤ c * (2*τ)^2 * (2*(Y+H)) / (g/4) := by
      exact div_le_div₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hr 2) hc')
          (by linarith only [hres,hH]) (by positivity) (by positivity))
        (by positivity) hd
    _ = (1600*(1+pairCost 64)*(2*(2*(Radii.window N M+1))+1)^2 * cellPrice N M) /
        g * τ^2 * (Y+H) := by unfold c; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h.rate hg.le) (sq_nonneg _)) (by positivity)

theorem crude_scaled (h : CrudeLevel D u (Radii.window N M) δ)
    (ht : CrudeBudget N θ M ε) (hm : 0 < (m u:ℝ)) (hR : 0 < Radii.window N M)
    (hr : Radii.window N M + 1 ≤ r*m u) (ht' : r*m u ≤ 2*τ)
    (hg : 0 < g) (hd : g/4 ≤ |δ|) (hσ : 0 < σ) (hH : 0 ≤ H) (hY : 0 ≤ Y) (hL : 0 < L)
    (v : Raw.Scan Ω UnitTorus (Tag m L) A) (a : Fin (n+1) → Channel)
    (hb : ∀ s i t, Bound ν₀ 128 (v.G (crudePair (m:=m) u s i).1 t)
      (cellPrice N M * (2*Y + reserve N H) / σ))
    (b : Seed.Cover r) (j : Fin b.n) :
    let V := (v.readings W a).motion W (D.stencil n)
    Capped ν₀ 128 (fun z => crudeCell b j (σ • crudeSlice V u z))
      (N^ε/g * τ^2 * (Y+H)) := by
  have hN := zero_lt_one.trans_le ht.large
  have hc : 0 ≤ cellPrice N M * (2*Y + reserve N H) / σ := by
    unfold cellPrice reserve; positivity
  have ha := crude_average W h hm hR hr b j v a (by decide : (64:ℕ) ≠ 0) hc hL hb
  have hρ := (show 0 ≤ Radii.window N M + 1 by positivity).trans hr
  have hcost := crude_fee_bound ht hg hd hσ hH hY hρ ht'
  simp_rw [map_smul]
  exact ((ha.scale σ).mono (by rw [Real.norm_of_nonneg hσ.le]; exact hcost)).capped


end Lattice
end Critical.Tangent.Cylindrical.Local
