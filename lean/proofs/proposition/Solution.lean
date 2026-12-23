import Target
import Mathlib

open Polynomial Filter

private noncomputable def sixBH.poly (c : ℤ) : Polynomial ℤ := C 2 * X^2 + C c

private theorem sixBH.degree (c : ℤ) : (sixBH.poly c).degree = 2 := by
  unfold sixBH.poly
  rw [degree_add_eq_left_of_degree_lt]
  · exact degree_C_mul_X_pow 2 (by decide)
  · rw [degree_C_mul_X_pow 2 (show (2:ℤ) ≠ 0 by decide)]
    exact (degree_C_le).trans_lt (by decide : (0 : WithBot ℕ) < 2)

private theorem sixBH.leading (c : ℤ) : (sixBH.poly c).leadingCoeff = 2 := by
  unfold sixBH.poly
  rw [leadingCoeff_add_of_degree_lt', leadingCoeff_C_mul_X_pow]
  rw [degree_C_mul_X_pow 2 (show (2:ℤ) ≠ 0 by decide)]
  exact degree_C_le.trans_lt (by decide : (0 : WithBot ℕ) < 2)

private theorem sixBH.primitive (c : ℤ) (hc : c = -3 ∨ c = 3) : (sixBH.poly c).IsPrimitive := by
  intro r hr
  have hd := (C_dvd_iff_dvd_coeff _ _).mp hr
  have hcoeff : (sixBH.poly c).coeff 2 = (2:ℤ) := by
    unfold sixBH.poly
    rw [coeff_add, coeff_C_mul_X_pow, coeff_C]
    norm_num
  have h2 : r ∣ (2 : ℤ) := hcoeff ▸ hd 2
  have hc' : r ∣ c := by simpa [sixBH.poly, coeff_C_mul_X_pow] using hd 0
  have h3 : r ∣ (3 : ℤ) := by
    rcases hc with rfl | rfl
    · simpa using hc'
    · exact hc'
  apply isUnit_iff_dvd_one.mpr
  simpa using (dvd_sub h3 h2)

private theorem sixBH.irred (c : ℤ) (hc : c = -3 ∨ c = 3) : Irreducible (sixBH.poly c) := by
  have h3 : Prime (3 : ℤ) := by norm_num
  let P : Ideal ℤ := Ideal.span {3}
  have hP : P.IsPrime := (Ideal.span_singleton_prime (show (3:ℤ) ≠ 0 by decide)).mpr h3
  apply Polynomial.irreducible_of_eisenstein_criterion hP
  · rw [sixBH.leading]
    change (2:ℤ) ∉ Ideal.span {(3:ℤ)}
    rw [Ideal.mem_span_singleton]
    decide
  · intro n hn
    rw [sixBH.degree] at hn
    have hn2 : n < 2 := by exact_mod_cast hn
    change (sixBH.poly c).coeff n ∈ Ideal.span {(3:ℤ)}
    rw [Ideal.mem_span_singleton]
    interval_cases n
    · simp [sixBH.poly]
      rcases hc with rfl | rfl <;> decide
    · unfold sixBH.poly
      rw [coeff_add, coeff_C_mul_X_pow, coeff_C]
      norm_num
  · rw [sixBH.degree]
    decide
  · change (sixBH.poly c).coeff 0 ∉ (Ideal.span {(3:ℤ)})^2
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rcases hc with rfl | rfl <;> simp [sixBH.poly]
  · exact sixBH.primitive c hc

private noncomputable def sixBH.family : Finset (Polynomial ℤ) := {sixBH.poly (-3), sixBH.poly 3}

private theorem sixBH.members {f : Polynomial ℤ} (hf : f ∈ sixBH.family) :
    f = sixBH.poly (-3) ∨ f = sixBH.poly 3 := by
  simpa [sixBH.family] using hf

private theorem sixBH.no_collision : sixBH.poly (-3) ≠ sixBH.poly 3 := by
  intro h
  have he := congrArg (fun p : Polynomial ℤ => p.coeff 0) h
  norm_num [sixBH.poly, coeff_C_mul_X_pow] at he

private theorem sixBH.card : sixBH.family.card = 2 := by
  simp [sixBH.family, sixBH.no_collision]

private theorem sixBH.degree_product : ∏ f ∈ sixBH.family, f.natDegree = 4 := by
  have hnd (c : ℤ) : (sixBH.poly c).natDegree = 2 :=
    natDegree_eq_of_degree_eq_some (sixBH.degree c)
  simp [sixBH.family, Finset.prod_insert, sixBH.no_collision, hnd]

private theorem sixBH.eval (c : ℤ) (n : ℕ) :
    (sixBH.poly c).eval (n:ℤ) = 2 * (n:ℤ)^2 + c := by simp [sixBH.poly]

private theorem sixBH.admissible (p : ℕ) (hp : p.Prime) :
    ∃ n : ℕ, ∀ f ∈ sixBH.family, ¬ ((p:ℤ) ∣ f.eval (n:ℤ)) := by
  by_cases h : p=3
  · subst p
    refine ⟨1, fun f hf => ?_⟩
    rcases sixBH.members hf with rfl | rfl <;> rw [sixBH.eval] <;> decide
  · have hnd : ¬ p ∣ (3 : ℕ) := fun hdiv =>
      Or.elim ((Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdiv)
        hp.ne_one h
    have hnd' : ¬ (p:ℤ) ∣ (3:ℤ) := by exact_mod_cast hnd
    refine ⟨0, fun f hf => ?_⟩
    rcases sixBH.members hf with rfl | rfl <;> simpa [sixBH.poly] using hnd'

private def sixBH.solutions (N : ℕ) : Set ℕ :=
  {n | 0 < n ∧ n ≤ N ∧
    ∀ f ∈ sixBH.family, 0 < f.eval (n:ℤ) ∧ (f.eval (n:ℤ)).natAbs.Prime}

private theorem sixBH.root {N n : ℕ} (hn : n ∈ sixBH.solutions N) : sixRoot (2*n) := by
  have hneg := hn.2.2 (sixBH.poly (-3)) (by simp [sixBH.family])
  have hpos := hn.2.2 (sixBH.poly 3) (by simp [sixBH.family])
  let p := ((sixBH.poly (-3)).eval (n:ℤ)).natAbs
  let q := ((sixBH.poly 3).eval (n:ℤ)).natAbs
  have hp : (p:ℤ) = 2*(n:ℤ)^2-3 := by
    dsimp [p]
    rw [Int.natAbs_of_nonneg hneg.1.le, sixBH.eval]
    ring
  have hq : (q:ℤ) = 2*(n:ℤ)^2+3 := by
    dsimp [q]
    rw [Int.natAbs_of_nonneg hpos.1.le, sixBH.eval]
  have hgap : p+6=q := by exact_mod_cast (show (p:ℤ)+6=(q:ℤ) by linarith)
  refine ⟨p,hneg.2, hgap ▸ hpos.2, ?_⟩
  rw [hgap]
  exact_mod_cast (show ((2:ℤ)*(n:ℤ))^2=(p:ℤ)+(q:ℤ) by nlinarith)

theorem wishpool_solution : wishpool_target_prop := by
  intro hBH B
  have hnonempty : sixBH.family.Nonempty := ⟨sixBH.poly (-3), by simp [sixBH.family]⟩
  have hpoly (f : Polynomial ℤ) (hf : f ∈ sixBH.family) :
      1 ≤ f.degree ∧ Irreducible f ∧ 0 < f.leadingCoeff := by
    rcases sixBH.members hf with rfl | rfl
    · exact ⟨by rw [sixBH.degree]; decide, sixBH.irred _ (Or.inl rfl),
        by rw [sixBH.leading]; decide⟩
    · exact ⟨by rw [sixBH.degree]; decide, sixBH.irred _ (Or.inr rfl),
        by rw [sixBH.leading]; decide⟩
  obtain ⟨C, hC, _, hQ⟩ := hBH sixBH.family hnonempty hpoly sixBH.admissible
  change Tendsto (fun N : ℕ =>
    ((sixBH.solutions N).ncard:ℝ) /
    (C / (↑(∏ f ∈ sixBH.family, f.natDegree) : ℝ) * (N:ℝ) / (Real.log (N:ℝ))^sixBH.family.card))
    atTop (nhds 1) at hQ
  rw [sixBH.degree_product, sixBH.card] at hQ
  norm_num at hQ
  have hsmall : Tendsto (fun N : ℕ => (Real.log (N:ℝ))^2 / (C / 4 * (N:ℝ))) atTop (nhds 0) := by
    have ht := (Real.tendsto_pow_log_div_mul_add_atTop (C/4) 0 2 (by positivity)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Function.comp_def] using ht
  by_contra! hn
  have hlimit (N : ℕ) : (sixBH.solutions N).ncard ≤ B+1 := by
    rw [← Set.ncard_Iic_nat B]
    apply Set.ncard_le_ncard _ (Set.finite_Iic B)
    intro n hn'
    have hb : ¬ B < 2*n := fun hlt => hn (2*n) hlt (sixBH.root hn')
    exact (show n ≤ B from by omega)
  have hhalf := (tendsto_order.1 hQ).1 (1/2 : ℝ) (by norm_num)
  have htail := (tendsto_order.1 hsmall).2 (1 / (2*(B+1 : ℝ))) (by positivity)
  obtain ⟨N, hratio, hden⟩ := (hhalf.and htail).exists
  rw [div_div_eq_mul_div, mul_div_assoc] at hratio
  have hsize : ((sixBH.solutions N).ncard : ℝ) ≤ B+1 := by exact_mod_cast hlimit N
  have hden₀ : 0 ≤ (Real.log (N:ℝ))^2 / (C/4*(N:ℝ)) := by positivity
  have hle := mul_le_mul_of_nonneg_right hsize hden₀
  have hh := mul_lt_mul_of_pos_left hden (show 0 < (B+1:ℝ) by positivity)
  have hnormal : (B+1 : ℝ) * (1 / (2*(B+1))) = 1/2 := by field_simp
  linarith
