[← Índice](../../../README.es.md) · [English](paper.en.md) / Español

# ¿Cuántas aristas adicionales hay que borrar tras eliminar un vértice?

**Pascual · Mina π-onera**  
Nota de investigación 1 · 25 de diciembre de 2026 · Investigación asistida por IA, enviada para revisión · [Erdős 85](https://www.erdosproblems.com/85)

## Una cota condicional

Sea k impar y k ≥ 5. Sea G un grafo simple de k² vértices, sin ciclos de longitud cuatro y con grado mínimo al menos k. Elegimos un vértice v de grado k. Escribimos S = N(v) y llamamos T al conjunto de los demás vértices, excluido v. Sea F cualquier grafo simple sobre exactamente los vértices de G−v, con grado mínimo al menos k y sin ciclos de cuatro. También se excluyen los ciclos con cuerdas.

Sea D el número de aristas de G−v ausentes en F. Las k aristas que desaparecen con v quedan fuera del recuento. Se permite añadir cualquier arista compatible con las hipótesis sobre F. En G, q cuenta los vértices de grado k de S y t los de grado k+1 de T.

**Teorema.** 4D ≥ q+t y 2q ≥ k+1. En particular, D ≥ ⌈(k+1)/8⌉.

Para k = 9, si existen ambos grafos, hay que borrar al menos dos aristas adicionales. Desconocemos si la cota es óptima y si existe tal grafo inicial. Para k = 5 y 7, los valores de Ramsey conocidos ya excluyen G [1–3]. La cota limita una forma de transformar ejemplos. Quedan abiertas la cuestión de la monotonía eventual de Erdős 85 y la posibilidad de ejemplos sin relación entre sí.

## Demostración

**Grados.** Desde un vértice fijo, los recorridos de dos pasos sin retroceso tienen extremos finales distintos. Por tanto, (k−1)d(x) no supera el número de vértices menos uno. En G, el grado máximo es a lo sumo k+1. Como F tiene k²−1 vértices, es k-regular.

**Bloques.** Sean h = k−2 y Bₓ = N_G(x) ∩ T para x en S. Dos vértices distintos tienen a lo sumo un vecino común. Por tanto, G[S] consta de aristas disjuntas y posibles vértices aislados. Los bloques son disjuntos y cada uno tiene al menos h elementos. Cada elemento de un bloque tiene al menos h+1 vecinos en T. Dos elementos del mismo bloque ya comparten a x, así que no pueden alcanzar en un paso el mismo vértice de T. El bloque alcanza al menos (h+1)|Bₓ| puntos distintos de T. Como |T| = h²+3h+1, los bloques tienen tamaño h o h+1. Llamaremos grandes a los segundos.

Un bloque grande deja sin alcanzar a lo sumo h puntos de T. Por ello, hay una arista entre cualesquiera dos bloques grandes. En cambio, unir los bloques de dos vértices adyacentes de S cerraría un ciclo de cuatro. Así, cada vértice de grado k+1 en S tiene una pareja distinta de grado k en S. Puesto que k es impar, 2q ≥ k+1.

**Una obstrucción local.** Para cualesquiera x,y no adyacentes en S hay una arista entre Bₓ y Bᵧ. Ya hemos tratado el caso de dos bloques grandes. En otro caso, supongamos |Bₓ|=h. Entonces x tiene pareja z en S. Si no hubiera arista hacia Bᵧ, Bₓ dejaría sin alcanzar tanto Bᵧ como B_z y también algún punto del propio Bₓ, pues su grafo inducido tiene grado máximo uno y orden impar. A lo sumo puede dejar sin alcanzar 2h+1 puntos. Por tanto, Bᵧ y B_z tendrían tamaño h y no cabría ninguna omisión adicional. Sin embargo, S tiene un vértice aislado w cuyo bloque es necesariamente grande. Cada punto de Bₓ tiene a lo sumo un vecino en B_w por la unicidad del vecino común. Queda al menos un punto de B_w sin alcanzar, una contradicción. Así obtenemos un camino de tres aristas de x a y en G−v.

**Recuento.** Denotemos por aSS, aST y aTT las cantidades de aristas añadidas dentro de S, entre S y T y dentro de T. Usemos bSS, bST y bTT para las eliminadas. Restando las sumas de grados de G−v a las de F en cada parte obtenemos

    q = 2aSS + aST − 2bSS − bST
    −t = 2aTT + aST − 2bTT − bST.

Marcamos los vértices de S incidentes en alguna arista ST eliminada. Cada vértice marcado gana como máximo una arista más de las que pierde. Hay a lo sumo bST vértices marcados y en total pierden a lo sumo bST+2bSS incidencias. Como máximo 2bST+2bSS aristas SS añadidas tocan una marca.

Para cada nueva arista SS restante, xy, elegimos el camino anterior. Sus dos aristas exteriores sobreviven. Por tanto, la arista central TT tuvo que eliminarse. Esta arista determina de forma única el par no ordenado de bloques. Así se contabilizan a lo sumo bTT adiciones más. Restando las identidades de grados obtenemos

    q+t = 2(aSS − bSS + bTT − aTT)
        ≤ 4bST + 2bSS + 4bTT − 2aTT ≤ 4D.

## Contexto y atribución

Consideramos grafos iniciales arbitrarios que satisfacen las condiciones indicadas. El trabajo [4] excluye una reparación limitada a los vecinos en una construcción particular de polaridad binaria de orden q²+1 mediante caminos de tres aristas. La referencia [3] estudia los bloques en grafos de orden cuadrado impar, en especial alrededor de un vértice de grado k+1. Las cotas de pérdidas de [5] se refieren a modelos de incidencia específicos. No reivindicamos prioridad sobre esos métodos. Agradecemos referencias a cotas equivalentes o más fuertes.

1. [L. Boza, Exact Values and Bounds for Ramsey Numbers of C₄ Versus a Star Graph](https://arxiv.org/abs/2409.12770), tablas para 20 hojas.
2. [Walters et al., A Drop at Forty-Nine in Erdős Problem 85](https://doi.org/10.5281/zenodo.23519149).
3. [D. Niedbala Giraudin, Every C₄-free graph on 49 vertices has a vertex of degree at most 6, independent verification](https://hexagonmath.org/pdf/2611.00091v2), §3.
4. [Walters et al., binary endpoint vertex repair, commit 2d48a5307e](https://github.com/rjwalters/lean-genius/commit/2d48a5307e).
5. [C. Davis, Extensions and rigidity](https://itsdavis.com/solved-conjectures/results/erdos-85-four-cycle-threshold/extensions/).

## Reproducción y contribuciones

Los [archivos Lean](../../../lean/Bound.lean) incluyen Mine.deletionBound (k=m+2) y Mine.minimumDeletions. Original se define en Theorems.lean y Target en Charge.lean. Free expresa la unicidad del vecino común cuando existe. Las aristas se cuentan una vez en listas sin duplicados. El álgebra adicional del texto explica el argumento. Las conclusiones comprobadas son las desigualdades enunciadas.

Con Python 3 y la distribución oficial de Lean 4.35.0, incluidos leanexport, leanchecker y leanchecker-paranoid, ejecutar desde la raíz del repositorio

    python lean/verificar.py /ruta/a/lean-4.35.0/bin

El [registro de verificación](../../../lean/verificacion.txt) recoge las huellas de las fuentes y los certificados. Ambos comprobadores usan el núcleo de Lean. Los axiomas declarados son propext, Classical.choice y Quot.sound. Queda pendiente la revisión matemática y bibliográfica por pares.

Pascual inició y dirigió el proyecto. GPT-6.3 Astra propuso y sintetizó argumentos, GPT-6.1 Terra exploró y criticó casos, GPT-6 Luna organizó las referencias aportadas y Codex formalizó la prueba, ejecutó las comprobaciones y redactó la nota. La investigación contó con asistencia de IA. La verificación humana independiente y la originalidad siguen pendientes.
